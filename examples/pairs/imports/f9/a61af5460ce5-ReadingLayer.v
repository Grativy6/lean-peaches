(* Formal polynomial coefficients for the earlier, independent screen.
   The local symbol uses the highest surviving coefficient after division
   by the common power of two. Work entirely with integers. *)
From Stdlib Require Import List ZArith Arith Lia Ring Bool.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix.
Import ListNotations.
Open Scope Z_scope.

Definition tape := list Z.
Definition atC (p:tape) j := nth j p 0.
Definition scaled z (p:tape) := map (Z.mul z) p.
Fixpoint blend (p q:tape) : tape :=
 match p,q with
 | [],_=>q
 | _,[]=>p
 | x::xs,y::ys=>x+y::blend xs ys
 end.
Definition liftX a d i p := blend (scaled (a-Z.of_nat i) p) (0::scaled (bits d) p).
Lemma void j : atC [] j=0.
Proof. destruct j;reflexivity. Qed.
Lemma scale_at z p j : atC (scaled z p) j=z*atC p j.
Proof.
  revert j. induction p as [|a p I];intros [|j];try reflexivity;try (cbn;ring). apply I.
Qed.
Lemma blend_at p q j : atC (blend p q) j=atC p j+atC q j.
Proof.
  revert q j;induction p;intros [|x q] [|j];try reflexivity;try (cbn [blend atC nth];ring).
  exact (IHp q j).
Qed.

Lemma first a d i p : atC (liftX a d i p) O=(a-Z.of_nat i)*atC p O.
Proof. unfold liftX;rewrite blend_at,scale_at. cbn [atC nth];ring. Qed.
Lemma next a d i p j :
   atC (liftX a d i p) (S j)=(a-Z.of_nat i)*atC p (S j)+bits d*atC p j.
Proof.
  unfold liftX;rewrite blend_at,scale_at. change (atC (0::scaled (bits d) p) (S j)) with
    (atC (scaled (bits d) p) j). rewrite scale_at;reflexivity.
Qed.

Definition floor_at v p := forall i,(bits v|atC p i).
Definition edge v n p :=
  floor_at v p /\ ~(bits (S v)|atC p n) /\
    forall i,(n<i)%nat -> (bits (S v)|atC p i).

Lemma floor_scale v p z : (bits v|z) -> floor_at v (scaled z p).
Proof. intros Z0 i;rewrite scale_at;now apply Z.divide_mul_l. Qed.

Lemma factor_floor a d i v p :
  floor_at v p -> floor_at (height (a-Z.of_nat i) d+v) (liftX a d i p).
Proof.
  intros F j. rewrite concat.
  destruct j;[rewrite first;apply times_dvd;[apply low_cost|apply F]|].
  rewrite next;apply Z.divide_add_r;apply times_dvd;
    [apply low_cost|apply F|apply raise_bits,low_height|apply F].
Qed.

Lemma edge_shift v n p q : edge v n p -> floor_at (S v) q -> edge v n (blend p q).
Proof.
  intros [A [B C]] Q. split.
  - intro i;rewrite blend_at;apply Z.divide_add_r;[apply A|apply (lower _ (S v));[lia|apply Q]].
  - split.
    + rewrite blend_at. intro E. apply B.
      replace (atC p n) with (atC p n+atC q n-atC q n) by ring. apply Z.divide_sub_r;auto.
    + intros i I;rewrite blend_at;apply Z.divide_add_r;auto.
Qed.

Lemma times_exact h v x y : (exists u,x=bits h*(1+2*u)) ->
  ~(bits (S v)|y) -> ~(bits (S (h+v))|x*y).
Proof.
  intros [u U] F [m M]. apply F.
  replace (S (h+v)) with (h+S v)%nat in M by lia. rewrite concat,U in M.
  apply (discard _ u). exists m.
  apply (Z.mul_reg_l _ _ (bits h) (nonzero h)).
  rewrite Z.mul_assoc,(Z.add_comm _ 1),M;ring.
Qed.
Lemma keep_odd b x y : ~(b|x) -> (b|y) -> ~(b|x+y).
Proof.
  intros X Y F;apply X. replace x with (x+y-y) by ring;now apply Z.divide_sub_r.
Qed.
Definition tag a d i := if (height (a-Z.of_nat i) d=?d)%nat then 1%nat else O.

Lemma factor_edge a d i v p n : edge v n p ->
 edge (height (a-Z.of_nat i) d+v) (tag a d i+n) (liftX a d i p).
Proof.
  intros [A [B C]]. split;[apply factor_floor,A|].
  unfold tag. destruct (height_cases (a-Z.of_nat i) d) as [[H W]|[H W]].
  - set (h:=height _ _) in *.
    assert (N:(h=?d)%nat=false) by (apply Nat.eqb_neq;lia).
    rewrite N,Nat.add_0_l. split.
    + pose proof (times_exact h v _ _ W B) as P.
      destruct n;[now rewrite first|]. rewrite next;apply keep_odd;[exact P|].
      rewrite <- Nat.add_succ_l,concat. apply times_dvd;[apply raise_bits;lia|apply A].
    + intros [|j] J;[lia|]. rewrite next;apply Z.divide_add_r.
      * replace (S (h+v)) with (h+S v)%nat by lia.
        rewrite concat. apply times_dvd;[unfold h;apply low_cost|apply C;lia].
      * rewrite <- Nat.add_succ_l,concat;apply times_dvd;[apply raise_bits;lia|apply A].
  - rewrite H,Nat.eqb_refl. cbn [Nat.add]. split.
    + rewrite next,Z.add_comm. apply keep_odd.
      * apply times_exact;[exists 0;ring|assumption].
      * replace (S (d+v)) with (d+S v)%nat by lia.
        rewrite concat;apply times_dvd;[assumption|apply C;lia].
    + intros [|j] J;[lia|]. rewrite next.
      replace (S (d+v)) with (d+S v)%nat by lia.
      rewrite concat;apply Z.divide_add_r;apply times_dvd;
        [assumption|apply C;lia|apply Z.divide_refl|apply C;lia].
Qed.

Require WordLifts.
Lemma tag_iff a d i : 0<=a<bits d ->
  (tag a d i=1%nat <-> Z.of_nat i mod bits d=a).
Proof.
  intro A.
  assert (E:(bits d|a-Z.of_nat i) <-> Z.of_nat i mod bits d=a).
  { rewrite <-WordLifts.mod_equal,Z.mod_small by exact A. split;apply eq_sym. }
  unfold tag. destruct (height_cases (a-Z.of_nat i) d) as [[L [u U]]|[L W]].
  - destruct (Nat.eqb_spec (height (a-Z.of_nat i) d) d);[lia|].
    split;[discriminate|]. intro V. apply E in V.
    destruct (lower (S (height (a-Z.of_nat i) d)) _ _ L V) as [z Z0].
    rewrite twice in Z0.
    assert (D:1+2*u=z*2).
    { apply (Z.mul_reg_l _ _ (bits (height (a-Z.of_nat i) d)) (nonzero _)).
      rewrite <-U at 1.
      rewrite Z0 at 1. ring. }
    lia.
  - rewrite L,Nat.eqb_refl;split;[intro;apply E,W|easy].
Qed.

Fixpoint base a d n : tape :=
 match n with O=>[1] | S i=>liftX a d i (base a d i) end.
Fixpoint headrow k a d n : tape :=
 match n with O=>[1] | S i=>
    blend (liftX a d (S i) (headrow k a d i)) (scaled (weight k (S i)) (base a d (S i)))
 end.
Fixpoint samples a d k :=
 match k with
 | O=>tag a d O
 | S i=>(tag a d k+samples a d i)%nat
 end.

Lemma base_floor a d i : floor_at (fee a d i) (base a d i).
Proof.
  induction i;[intro;apply Z.divide_1_l|].
  exact (factor_floor _ _ _ _ _ IHi).
Qed.

Definition has_symbol k a d i r :=
  exists v j,(v+d<=i+fee a d (S i))%nat /\
     edge v j (headrow k a d i) /\ (j+1=samples a d i+r)%nat.

Lemma pass_step k a d i r : has_symbol k a d i r -> has_symbol k a d (S i) r.
Proof.
  intros [v [j [H [W P]]]]. set (h:=height (a-Z.of_nat (S i)) d).
  exists (h+v)%nat,(tag a d (S i)+j)%nat.
  split;[change (h+v+d<=S i+(h+fee a d (S i)))%nat;lia|].
  split;[|cbn [samples];lia]. cbn [headrow].
  apply edge_shift;[apply factor_edge,W|].
  intro t;rewrite scale_at.
  apply (lower _ (S i+fee a d (S i))).
  - unfold h;pose proof (low_height (a-Z.of_nat (S i)) d);lia.
  - rewrite concat;apply times_dvd;[unfold weight;exists (phase (S i)*Z.of_nat (FlatRoster.bin k (S i)));ring|apply base_floor].
Qed.

Definition symbol k a d r := has_symbol k a d k r.
Theorem threshold k a d c r : (c<=k)%nat -> has_symbol k a d c r -> symbol k a d r.
Proof.
  intros C F. unfold symbol. assert (go:forall i,(c<=i)%nat -> has_symbol k a d i r).
  { intros i H;induction H;[exact F|apply pass_step;assumption]. }
  apply go,C.
Qed.

Lemma below v j u i p : edge v j p -> edge u i p ->
    (u<=v)%nat /\ (u=v -> (j<=i)%nat).
Proof.
  intros [_ [A _]] [T [_ B]];split.
  - destruct (le_dec u v);[assumption|].
    exfalso;apply A,(lower _ u);[lia|apply T].
  - intros ->;destruct (le_dec j i);[assumption|].
    exfalso;apply A,B;lia.
Qed.
Theorem symbol_unique k a d r s : symbol k a d r -> symbol k a d s -> r=s.
Proof.
  intros [v [j [_ [A B]]]] [w [i [_ [C D]]]].
  destruct (below _ _ _ _ _ A C) as [M N],(below _ _ _ _ _ C A) as [L P];lia.
Qed.

Fixpoint evaluate t (p:tape) :=
 match p with []=>0 | z::xs=>z+t*evaluate t xs end.
Lemma add_value x p q : evaluate x (blend p q)=evaluate x p+evaluate x q.
Proof.
  revert q;induction p;intros [|u q];cbn [blend evaluate];try ring.
  rewrite IHp;ring.
Qed.
Lemma scale_value x z p : evaluate x (scaled z p)=z*evaluate x p.
Proof. induction p;[cbn [scaled map evaluate];ring|]. change (z*a+x*evaluate x (scaled z p)=z*(a+x*evaluate x p)).
  rewrite IHp;ring.
Qed.
Lemma shifted t a d i p :
    evaluate t (liftX a d i p)=(a+bits d*t-Z.of_nat i)*evaluate t p.
Proof. unfold liftX. rewrite add_value. cbn [evaluate]. rewrite !scale_value;ring. Qed.
Lemma base_eval a d i t : evaluate t (base a d i)=falling i (a+bits d*t).
Proof.
  induction i;[cbn [base falling evaluate];ring|].
  cbn [base falling];rewrite shifted,IHi;reflexivity.
Qed.
Theorem coeff_eval k a d i t : evaluate t (headrow k a d i)=prefix k i (a+bits d*t).
Proof.
  induction i;[cbn [headrow prefix evaluate];ring|].
  cbn [headrow prefix]. rewrite add_value,scale_value,shifted,IHi,base_eval;reflexivity.
Qed.

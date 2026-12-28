(* A live cell gains exactly one bit of input per additional bit of
   requested divisibility. This statement is independent of the six rows. *)
From Stdlib Require Import ZArith List Lia.
Require Import PolynomialRows SplitRows AffineRows.
Import ListNotations.
Open Scope Z_scope.

Definition flat_at d (f:Z->Z) := forall x, exists u, f x=bits d*(2*u+1).
Definition live_at d (f:Z->Z) := (bits d|f 0) /\
  forall x y, exists u,f x-f y=(x-y)*bits d*(2*u+1).

Lemma high_ok j x : high j x=true -> (bits j|x).
Proof.
  unfold high. rewrite Bool.orb_true_iff,Z.eqb_eq,Nat.leb_le.
  intros [->|T];[apply Z.divide_0_r|].
  destruct (Z.eq_dec x 0) as [->|N];[apply Z.divide_0_r|].
  apply (lower _ _ x T). destruct (extract _ N) as [u H].
  exists (2*u+1). rewrite H at 1. ring.
Qed.
Lemma exact_ok j x : exact_bit j x=true -> exists u,x=bits j*(2*u+1).
Proof.
  unfold exact_bit. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Z.eqb_neq,Nat.eqb_eq.
  intros [N ->]. now apply extract.
Qed.

Lemma high_value j q : forallb (high j) q=true ->
   (forall x, (bits j|value q x)) /\ (forall x y, ((x-y)*bits j|value q x-value q y)).
Proof.
  induction q as [|a q I];intro H;cbn [value].
  - split;intros;try rewrite Z.sub_diag;apply Z.divide_0_r.
  - cbn [forallb] in H. apply Bool.andb_true_iff in H. destruct H as [A B].
    destruct (I B) as [V P]. apply high_ok in A.
    split.
    + intro x. apply Z.divide_add_r;[exact A|]. apply Z.divide_mul_r. apply V.
    + intros x y. destruct (V x) as [u U],(P x y) as [v W].
      exists (u+y*v). replace (a+x*value q x-(a+y*value q y))
        with ((x-y)*value q x+y*(value q x-value q y)) by ring.
      rewrite W,U. ring.
Qed.

Lemma flat_value j a r : exact_bit j a=true -> forallb (high (S j)) r=true ->
   flat_at j (value (a::r)).
Proof.
  intros A B x. destruct (exact_ok _ _ A) as [u ->].
  destruct (proj1 (high_value _ _ B) x) as [v V].
  exists (u+x*v). cbn [value]. rewrite V,twice. ring.
Qed.
Lemma live_value j a b r :
    high j a=true -> exact_bit j b=true -> forallb (high (S j)) r=true ->
    live_at j (value (a::b::r)).
Proof.
  intros A B H. split.
  - cbn [value]. rewrite Z.mul_0_l,Z.add_0_r. now apply high_ok.
  - intros x y. destruct (exact_ok _ _ B) as [u ->].
    assert (R:forallb (high (S j)) (0::0::r)=true) by exact H.
    destruct (proj2 (high_value _ _ R) x y) as [v V].
    exists (u+v). cbn [value] in *.
    replace (a+x*(bits j*(2*u+1)+x*value r x) - (a+y*(bits j*(2*u+1)+y*value r y)))
      with ((x-y)*bits j*(2*u+1)+((0+x*(0+x*value r x))-(0+y*(0+y*value r y)))) by ring.
    rewrite V,twice. ring.
Qed.

Definition side a (f:Z->Z) x := f (a+2*x).

Lemma full_live d f : live_at d f -> forall x,(bits d|f x).
Proof.
  intros [[s C] T] x. destruct (T x 0) as [u U].
  exists (s+x*(2*u+1)). replace (f x) with (f 0+(f x-f 0)) by ring.
  rewrite U,C. ring.
Qed.
Lemma keep d f a : live_at d f -> (bits (S d)|f a) -> live_at (S d) (side a f).
Proof.
  intros [K T] D. unfold side. split;[now rewrite Z.mul_0_r,Z.add_0_r|].
  intros x y. destruct (T (a+2*x) (a+2*y)) as [u U]. exists u. rewrite U,twice. ring.
Qed.
Lemma stop d f a : live_at d f -> (exists z, f a=bits d*(2*z+1)) ->
   flat_at d (side a f).
Proof.
  intros [_ T] [z E] x. destruct (T (a+2*x) a) as [u U].
  exists (z+x*(2*u+1)). unfold side. replace (f (a+2*x)) with (f a+(f (a+2*x)-f a)) by ring.
  rewrite U,E. ring.
Qed.

Lemma split_cell d f : live_at d f ->
  (live_at (S d) (side 0 f) /\ flat_at d (side 1 f)) \/
  (flat_at d (side 0 f) /\ live_at (S d) (side 1 f)).
Proof.
  intro T. destruct (proj1 T) as [r R],(proj2 T 1 0) as [u U].
  pose proof (Z.div_mod r 2 ltac:(lia)) as A.
  pose proof (Z.mod_pos_bound r 2 ltac:(lia)).
  assert (E:r mod 2=0 \/ r mod 2=1) by lia.
  set (v:=r/2) in *. destruct E as [E|E];rewrite E in A;rewrite A in R.
  - left. split.
    + apply keep;[exact T|]. exists v. rewrite R,twice. ring.
    + apply stop;[exact T|]. exists (v+u).
      replace (f 1) with (f 0+(f 1-f 0)) by ring. rewrite U,R. ring.
  - right. split.
    + apply stop;[exact T|]. exists v. rewrite R. ring.
    + apply keep;[exact T|]. exists (v+u+1).
      replace (f 1) with (f 0+(f 1-f 0)) by ring. rewrite U,R,twice. ring.
Qed.

Definition lamp d x := if x mod bits d =? 0 then 1 else 0.
Lemma lit d x : (bits d | x) -> lamp d x=1.
Proof.
  intro H. apply Z.mod_divide in H;[|apply nonzero]. unfold lamp. now rewrite H.
Qed.
Lemma dark d x : ~(bits d | x) -> lamp d x=0.
Proof.
  intro H. unfold lamp. destruct (x mod bits d=?0) eqn:P;[|easy].
  exfalso. apply H. apply Z.mod_divide;[apply nonzero|now apply Z.eqb_eq].
Qed.

(* A literal sum over [0,m), with zero-based input positions. *)
Fixpoint visits (m:nat) (d:nat) (f:Z->Z) : Z :=
  match m with O=>0 | S i=>visits i d f+lamp d (f (Z.of_nat i)) end.
Definition count (height d:nat) f := visits (2^height)%nat d f.
Lemma pairs m d f : visits (m+m)%nat d f=
    visits m d (side 0 f)+visits m d (side 1 f).
Proof.
  induction m;[easy|]. replace (S m+S m)%nat with (S (S (m+m))) by lia.
  cbn [visits]. rewrite IHm,Nat2Z.inj_succ,Nat2Z.inj_add. unfold side.
  replace (Z.of_nat m+Z.of_nat m) with (0+2*Z.of_nat m) by ring.
  replace (Z.succ (0+2*Z.of_nat m)) with (1+2*Z.of_nat m) by ring. ring.
Qed.
Lemma split_count height d f :
    count (S height) d f = count height d (side 0 f)+count height d (side 1 f).
Proof.
  unfold count. rewrite Nat.pow_succ_r by lia. replace (2*2^height)%nat with
    (2^height+2^height)%nat by lia. apply pairs.
Qed.
Lemma constant height d f r : (forall x, lamp d (f x)=r) ->
   count height d f = bits height*r.
Proof.
  intro T. unfold count,bits. change (visits (2^height)%nat d f = Z.of_nat 2 ^ Z.of_nat height*r).
  rewrite <-Nat2Z.inj_pow. generalize (2^height)%nat. intro m. induction m;[easy|].
  cbn [visits]. rewrite IHm,T,Nat2Z.inj_succ. ring.
Qed.
Lemma flat_drop s d f : flat_at s f -> (s<d)%nat -> forall x,lamp d (f x)=0.
Proof.
  intros F J x. apply dark. intro A.
  apply (lower (S s) _ _ J) in A.
  destruct (F x) as [u U], A as [v V]. rewrite twice,U in V.
  assert (E:2*u+1=v*2).
  { apply (proj1 (Z.mul_cancel_l _ _ (bits s) (nonzero _))). rewrite V. ring. }
  lia.
Qed.

Lemma flat_formula height s d f : flat_at s f ->
  count height d f = if Nat.leb d s then bits height else 0.
Proof.
  intro E. destruct (Nat.leb d s) eqn:J.
  - apply Nat.leb_le in J. rewrite <- (Z.mul_1_r (bits height)).
    apply constant. intro x. apply lit. apply (lower _ _ _ J).
    destruct (E x) as [u U]. rewrite U. apply Z.divide_factor_l.
  - apply Nat.leb_gt in J. rewrite (constant _ _ _ _ (flat_drop s d f E J));ring.
Qed.

Lemma advance r s h f : live_at s f ->
   count (r+h) (r+s) f=bits h.
Proof.
  revert s f. induction r;intros s f H.
  - cbn [Nat.add]. rewrite <-(Z.mul_1_r (bits h)).
    apply constant. intro x. apply lit; now apply full_live.
  - cbn [Nat.add]. rewrite split_count.
    destruct (split_cell s f H) as [[A B]|[A B]].
    + rewrite (constant _ _ _ _ (flat_drop s (S (r+s)) _ B ltac:(lia))),Z.mul_0_r,Z.add_0_r.
      replace (S (r+s)) with (r+S s)%nat by lia. now apply IHr.
    + rewrite (constant _ _ _ _ (flat_drop s (S (r+s)) _ A ltac:(lia))),Z.mul_0_r,Z.add_0_l.
      replace (S (r+s)) with (r+S s)%nat by lia. now apply IHr.
Qed.
Lemma live_formula height s d f :
   live_at s f -> (d<=s+height)%nat -> count height d f=bits (height-(d-s)).
Proof.
  intros L T. destruct (le_dec d s) as [J|J].
  - replace (height-(d-s))%nat with height by lia. rewrite <-(Z.mul_1_r (bits height)).
    apply constant. intro x. apply lit. apply (lower _ _ _ J). now apply full_live.
  - pose proof (advance (d-s) s (height-(d-s)) f L) as E.
    replace (d-s+s)%nat with d in E by lia.
    replace (d-s+(height-(d-s)))%nat with height in E by lia. exact E.
Qed.

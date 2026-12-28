(* Truncated integer coefficients on x = a + 2^d T. A coefficient m places
   out may discard m*d more bits. The tail and all discarded terms have
   integral secants, so this estimate survives division by an input difference. *)
From Stdlib Require Import List ZArith Lia Arith Ring.
Require Import PolynomialRows SplitRows ScaledRows WordScale RawPrefix.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Fixpoint tracks d p (f:line) (xs:list Z) : Prop :=
  match xs with
  | [] => p=O /\ smooth f
  | x::ys => exists (g e:line), tracks d (p-d)%nat g ys /\ smooth e /\
       forall t,f t=x+bits d*t*g t+bits p*e t
  end.

Lemma all_smooth d p f xs : tracks d p f xs -> smooth f.
Proof.
  revert p f;induction xs as [|x xs I];intros p f G;[apply G|].
  destruct G as [g [e [R [V A]]]]. specialize (I _ _ R).
  assert (H:smooth (fun t=>x+bits d*t*g t+bits p*e t)) by auto 8 with smooth_db.
  intros t h;rewrite !A;apply H.
Qed.

Lemma track_same d p f g xs : tracks d p f xs -> (forall t,f t=g t) -> tracks d p g xs.
Proof.
  intros A B;destruct xs.
  - split;[apply A|intros t h;rewrite <-!B;apply A].
  - destruct A as [u [v [I [J R]]]]. exists u,v;repeat split;try assumption.
    intro t;rewrite <-B;apply R.
Qed.

Definition cap p := Z.ones (Z.of_nat p).
Fixpoint mix m a s w z (xs ys:list Z) :=
  match xs,ys with
  | x::ps,y::qs=> Z.land (z+s*a*x+w*y) m :: mix m a s w (s*x) ps qs
  | _,_=>[]
  end.

Lemma mixed d p M a s w z f g xs ys :
  (p<=M)%nat -> length xs=length ys ->
  tracks d p f xs -> tracks d p g ys ->
  tracks d p (fun t=>z+s*(a+bits d*t)*f t+w*g t) (mix (cap M) a s w z xs ys).
Proof.
  revert p f g z ys.
  induction xs as [|x xs I];intros p f g z ys B E R T;destruct ys as [|y ys];try discriminate.
  - cbn [tracks mix] in *. destruct R as [-> F],T as [_ G].
    split;[reflexivity|auto 9 with smooth_db].
  - destruct R as [u [r [U [V F]]]],T as [v [l [W [L G]]]].
    destruct (lower p M _ B (erase M (z+s*a*x+w*y))) as [c C].
    cbn [mix tracks]. exists (fun t=>s*x+s*(a+bits d*t)*u t+w*v t),
          (fun t=>c+s*(a+bits d*t)*r t+w*l t).
    split;[apply I;[lia|now injection E|assumption|assumption]|].
    split;[auto 9 with smooth_db|].
    intro t. rewrite F,G. unfold cap.
    set (b:=Z.land _ _) in *.
    replace b with (z+s*a*x+w*y-c*bits p) by lia;ring.
Qed.

Lemma single d p n c : (p<=S n*d)%nat ->
   tracks d p (fun _=>c) (c::repeat 0 n).
Proof.
  revert p c; induction n;intros p c A.
  - exists (fun _=>0),(fun _=>0). split.
    + cbn [repeat tracks];split;[lia|apply s_const].
    + split;[apply s_const|intros;ring].
  - exists (fun _=>0),(fun _=>0). split.
    + apply IHn;nia.
    + split;[apply s_const|intros;ring].
Qed.

Lemma mix_len m a s w z xs ys : length xs=length ys ->
    length (mix m a s w z xs ys)=length xs.
Proof.
  revert z ys. induction xs; intros z ys E;destruct ys;try easy.
  cbn [mix length];f_equal;apply IHxs;now injection E.
Qed.

(* Store i! times the prefix and the product times (-2)^i (K)_i.
   The update needs no division or expansion of K in unary. *)
Fixpoint sweep2 m n a b i :=
  match i with
  | O => let u:=1::repeat 0 n in (u,mix m a 1 0 0 u u)
  | S j =>
    let '(f,g):=sweep2 m n a b j in
    let r:=a-Z.of_nat i in
    let w:=(-2)*(b-Z.of_nat j) in
    (mix m r (Z.of_nat i) w 0 f g, mix m r w 0 0 g g)
  end.
Definition P k i a d (t:Z) := fact i*prefix k i (a+bits d*t).
Definition B k i a d (t:Z) := powerW k i*falling (S i) (a+bits d*t).

Lemma alignment p n a k d c : (p<=S n*d)%nat ->
   let '(xs,ys):=sweep2 (cap p) n a (Z.of_nat k) c in
   length xs=length ys /\ tracks d p (P k c a d) xs /\ tracks d p (B k c a d) ys.
Proof.
  intro E;induction c;cbn [sweep2].
  - pose proof (single d p n 1 E) as Y. split.
    + symmetry;apply mix_len;reflexivity.
    + split; [exact Y|].
      eapply track_same;[exact (mixed d p p a 1 0 0 _ _ _ _ (le_n _) eq_refl Y Y)|].
      intros t;unfold B. replace (powerW k 0) with 1 by (rewrite exactW;reflexivity).
      cbn [falling];change (0+1*(a+bits d*t)*1+0*1=1*((a+bits d*t-0)*1));ring.
  - destruct (sweep2 _ _ _ _ _) as [xs ys]. destruct IHc as [L [R T]].
    split;[rewrite !mix_len by auto;assumption|];split.
    + eapply track_same;[exact (mixed d p p _ _ _ 0 _ _ _ _ (le_n _) L R T)|].
      intros t;unfold P,B;cbn [fact prefix]. 
      replace ((-2)*(Z.of_nat k-Z.of_nat c)*(powerW k c*falling (S c) (a+bits d*t)))
        with (powerW k (S c)*falling (S c) (a+bits d*t))
        by (rewrite stepW;ring).
      unfold powerW;cbn [fact];ring.
    + eapply track_same;[exact (mixed d p p _ _ _ 0 _ _ _ _ (le_n _) eq_refl T T)|].
      intros t;unfold B. rewrite stepW.
      replace (falling (S (S c)) (a+bits d*t)) with
              ((a+bits d*t-Z.of_nat (S c))*falling (S c) (a+bits d*t)) by reflexivity.
      ring.
Qed.

(* Read out the first two coefficients and check the discarded tail. *)
Definition fits p x := Z.land x (cap p)=?0.
Lemma fits_ok p x : fits p x=true -> (bits p | x).
Proof.
  unfold fits,cap;rewrite Z.eqb_eq;intro E.
  pose proof (erase p x) as A;now rewrite E,Z.sub_0_r in A.
Qed.

Fixpoint clean d p xs :=
 match xs with
 | []=>true
 | x::ys=>fits p x && clean d (p-d)%nat ys
 end.
Lemma tail d p f xs : tracks d p f xs -> clean d p xs=true -> deep p f.
Proof.
  revert p f;induction xs as [|x xs I];intros p f A T.
  - destruct A as [-> F];split;[apply Z.divide_1_l|].
    intros t h. change (1*h | f (t+h)-f t);rewrite Z.mul_1_l;apply F.
  - destruct A as [g [e [R [V A]]]].
    cbn [clean] in T; apply Bool.andb_true_iff in T as [X U].
    specialize (I _ _ R U). clear U.
    assert (D:deep d (fun t=>bits d*t)).
    { split;[apply Z.divide_factor_l|intros t h;exists 1;ring]. }
    pose proof (deep_down (d+(p-d)) p _ ltac:(lia) (deep_times _ _ _ _ D I)) as H.
    split.
    + rewrite A. apply Z.divide_add_r;[|apply Z.divide_factor_l].
      apply Z.divide_add_r;[apply fits_ok,X|apply H].
    + intros t h. rewrite !A.
      destruct (proj2 H t h) as [m M], (V t h) as [u U].
      exists (m+u);rewrite Z.mul_add_distr_r,<-M.
      replace (u*(bits p*h)) with (bits p*(u*h)) by ring;rewrite <-U;ring.
Qed.

Definition first_only d p z xs :=
 match xs with
 | []=>false
 | x::ys=>fits p (x-z) && clean d (p-d)%nat ys
 end.
Lemma first_read d p f xs z : tracks d p f xs -> first_only d p z xs=true ->
     deep p (fun t=>f t-z).
Proof.
  destruct xs as [|x xs];[easy|].
  intros [g [e [R [V A]]]] C.
  eapply tail with (xs:=(x-z)::xs) (d:=d);[|exact C].
  exists g,e;split;[assumption|]. split;[assumption|].
  intro t;rewrite A;ring.
Qed.

Definition lead d i (b:bool) xs :=
 match xs with
 | []=>false
 | x::ys=>(if b then fits i x else fits (S i) (x-bits i))
           && first_only d (S i-d) (bits (i-d)*digit b) ys
 end.
Lemma leading_slope d i b f xs : (d<=i)%nat -> tracks d (S i) f xs ->
   lead d i b xs=true -> slope i b f.
Proof.
  destruct xs as [|x xs];[easy|].
  intros D [g [e [R [V F]]]] T. cbn [lead] in T.
  apply Bool.andb_true_iff in T as [A E].
  pose proof (first_read _ _ _ _ _ R E) as G.
  split.
  - rewrite F,twice. destruct b.
    + destruct (fits_ok _ _ A) as [m M];exists (m+2*e 0);rewrite M;split;[ring|discriminate].
    + destruct (fits_ok _ _ A) as [m M];rewrite twice in M.
      exists (1+2*(m+e 0));split;[|intros; eexists;reflexivity].
      replace x with (m*(2*bits i)+bits i) by lia;ring.
  - intros t h;rewrite !F.
    destruct (at_deep _ _ G (t+h)) as [m M], (proj2 G t h) as [n N], (V t h) as [u U].
    replace (S i-d)%nat with (S (i-d)) in M,N by lia;rewrite twice in M,N.
    replace (g (t+h)-bits (i-d)*digit b-(g t-bits (i-d)*digit b)) with
      (g (t+h)-g t) in N by ring.
    assert (Y:bits i=bits d*bits (i-d)) by (rewrite <-concat;f_equal;lia).
    exists (m+n*t+u).
    rewrite twice.
    replace (x+bits d*(t+h)*g (t+h)+2*bits i*e (t+h)-(x+bits d*t*g t+2*bits i*e t)) with
       (bits d*h*g (t+h)+bits d*t*(g (t+h)-g t)+2*bits i*(e (t+h)-e t)) by ring.
    rewrite N,U. replace (g (t+h)) with (m*(2*bits (i-d))+bits (i-d)*digit b) by lia.
    rewrite Y;ring.
Qed.

Definition rate c := depth (fact c).
Lemma nz_fac c : fact c<>0.
Proof. induction c;[easy|];cbn [fact]. apply Z.neq_mul_0;split;lia. Qed.

Definition checkDisk b a d c v live :=
 let i:=(v+rate c)%nat in let n:=(i/d)%nat in
 (d<=?v)%nat && (S i<=?S n*d)%nat &&
     lead d i live (fst (sweep2 (cap (S i)) n a b c)).

Lemma checked_disk k a d c v live :
  checkDisk (Z.of_nat k) a d c v live=true -> slope v live (disk (prefix k c) a d).
Proof.
  unfold checkDisk. set (i:=(v+rate c)%nat).
  set (n:=(i/d)%nat).
  intros T. repeat rewrite Bool.andb_true_iff in T. destruct T as [[D G] L].
  apply Nat.leb_le in D,G.
  pose proof (alignment _ _ a k _ c G) as A.
  destruct (sweep2 _ _ _ _ _) as [xs ys]. destruct A as [_ [M _]].
  eapply (undo _ (rate c) (fact c)); [apply smooth_disk,smooth_prefix|apply nz_fac|easy|].
  exact (leading_slope d i _ _ _ ltac:(unfold i;lia) M L).
Qed.

Definition checkPoint b a c q :=
 let p:=(q+rate c)%nat in
 fits p (hd 0 (fst (sweep2 (cap p) O a b c))).
Lemma checked_point k a c q :
  checkPoint (Z.of_nat k) a c q=true -> (bits q|prefix k c a).
Proof.
  unfold checkPoint;set (p:=(q+rate c)%nat).
  pose proof (alignment p 0 a k p c ltac:(lia)) as A.
  destruct (sweep2 _ _ _ _ _) as [xs ys]. destruct A as [L [M _]].
  destruct xs as [|x xs].
  - destruct M as [E _]. intro. assert (q=O) by (unfold p in E;lia).
    subst;apply Z.divide_1_l.
  - intros X. destruct M as [u [e [_ [_ F]]]].
    specialize (F 0); unfold P in F;rewrite Z.mul_0_r,Z.add_0_r in F.
    apply (strip (fact c) _ q p (nz_fac _));[apply le_n|].
    rewrite F,Z.mul_0_l,Z.add_0_r. apply Z.divide_add_r;[apply fits_ok,X|apply Z.divide_factor_l].
Qed.

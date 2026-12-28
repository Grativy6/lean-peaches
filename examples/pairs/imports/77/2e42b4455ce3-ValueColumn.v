(* The independent reserved-word test uses one scaled value, reducing
   after every multiplication. It does not carry a list of coefficients. *)
From Stdlib Require Import List Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows ThreeCorners Segment RawPrefix ScaledRows
       MixedTail WordScale ShortClock LowTape SmallWeights.
Import ListNotations.
Open Scope Z_scope.

Definition close p x y := (bits p | x-y).
Lemma same p x : close p x x.
Proof. unfold close;rewrite Z.sub_diag;apply Z.divide_0_r. Qed.
Lemma further p x y z : close p x y -> close p y z -> close p x z.
Proof.
  unfold close;intros A B;replace (x-z) with ((x-y)+(y-z)) by ring;now apply Z.divide_add_r.
Qed.
Lemma add_two p x y t u : close p x y -> close p t u -> close p (x+t) (y+u).
Proof.
  unfold close;intros A B;replace (x+t-(y+u)) with ((x-y)+(t-u)) by ring;now apply Z.divide_add_r.
Qed.
Lemma mult_two p x y t u : close p x y -> close p t u -> close p (x*t) (y*u).
Proof.
  unfold close;intros A B;replace (x*t-y*u) with (x*(t-u)+(x-y)*u) by ring.
  apply Z.divide_add_r;[apply Z.divide_mul_r|apply Z.divide_mul_l];assumption.
Qed.
Lemma mask_left p x y : close p x y -> close p (Z.land x (cap p)) y.
Proof.
  intro A. eapply further;[|exact A].
  unfold close;replace (Z.land x (cap p)-x) with (-(x-Z.land x (cap p))) by ring;apply Z.divide_opp_r,erase.
Qed.

Definition zcost a d i := height (a-Z.of_nat i) d.
Definition pole a d x i := Z.shiftr (x-Z.of_nat i) (Z.of_nat (zcost a d i)).
Lemma pole_paid a d x i : x mod bits d=a ->
    x-Z.of_nat i=bits (zcost a d i)*pole a d x i.
Proof.
  intro E. destruct (factor_fee x a (Z.of_nat i) d E) as [m M].
  unfold pole;rewrite Z.shiftr_div_pow2 by lia;fold (bits (zcost a d i)).
  fold (zcost a d i) in M. rewrite M,Z.div_mul by apply nonzero;ring.
Qed.
Lemma cost_paid a d i : bits (zcost a d i)*bits (d-zcost a d i)=bits d.
Proof.
  rewrite <-concat;f_equal;unfold zcost;pose proof (low_height (a-Z.of_nat i) d);lia.
Qed.

Fixpoint prod a d x n :=
 match n with O=>1 | S i=>pole a d x i*prod a d x i end.
Fixpoint sum k a d x n :=
 match n with
 | O=>0
 | S i=>pole a d x i*sum k a d x i+
           weight k i*bits (d-zcost a d i)*prod a d x i
 end.
Definition full k n x :=
 match n with O=>0 | S i=>prefix k i x end.
Lemma full_step k i x :
   full k (S i) x=(x-Z.of_nat i)*full k i x + weight k i*falling i x.
Proof.
  destruct i as [|i];[|reflexivity]. unfold weight;rewrite FlatRoster.left;cbn [full prefix falling].
  change (1=(x-0)*0+1*1);ring.
Qed.
Lemma product_value a d x n : x mod bits d=a ->
   falling n x=bits (fee a d n)*prod a d x n.
Proof.
  intro E;induction n;[reflexivity|].
  cbn [falling fee prod]. rewrite IHn,concat,(pole_paid a d x n E). unfold zcost;ring.
Qed.
Theorem sum_value k a d x n : x mod bits d=a ->
  bits d*full k n x=bits (fee a d n)*sum k a d x n.
Proof.
  intro E;induction n as [|i T];[cbn [full sum];ring|].
  rewrite full_step. cbn [sum fee]. rewrite concat, (product_value _ _ _ i E).
  fold (zcost a d i). rewrite (pole_paid _ _ _ i E).
  transitivity (bits (zcost a d i)*pole a d x i*(bits d*full k i x)+
                 bits d*weight k i*(bits (fee a d i)*prod a d x i));[ring|].
  rewrite T,<- (cost_paid a d i) at 1;ring.
Qed.

Fixpoint pointRun m a d x n (ws:list Z) :=
 match n with
 | O=>(0,1)
 | S i=>let '(s,g):=pointRun m a d x i (tl ws) in
         let r:=zcost a d i in
         let f:=Z.shiftr (x-Z.of_nat i) (Z.of_nat r) in
         let j:=Z.land (Z.shiftl (hd 0 ws) (Z.of_nat (d-r))) m in
         (Z.land (f*s+j*g) m,Z.land (g*f) m)
 end.

Lemma point_step m a d x i w ws : pointRun m a d x (S i) (w::ws) =
  let '(s,g):=pointRun m a d x i ws in
   (Z.land (pole a d x i*s + Z.land (Z.shiftl w (Z.of_nat (d-zcost a d i))) m*g) m,
      Z.land (g*pole a d x i) m).
Proof. reflexivity. Qed.

Lemma columns k a d x n ws R p : (p<=R)%nat -> aligned k R n ws ->
  let '(s,g):=pointRun (cap p) a d x (S n) ws in
  close p s (sum k a d x (S n)) /\ close p g (prod a d x (S n)).
Proof.
  intro H.
  assert (step:forall i w s g, (bits R|w-weight k i) ->
    close p s (sum k a d x i) -> close p g (prod a d x i) ->
    close p (Z.land (pole a d x i*s+
      Z.land (Z.shiftl w (Z.of_nat (d-zcost a d i))) (cap p)*g) (cap p)) (sum k a d x (S i)) /\
    close p (Z.land (g*pole a d x i) (cap p)) (prod a d x (S i))).
  { intros i w s g W A B;cbn [sum prod];split;apply mask_left.
    - apply add_two;[apply mult_two;[apply same|exact A]|].
      apply mult_two;[|exact B]. apply mask_left. rewrite Z.shiftl_mul_pow2 by lia.
      apply mult_two;[exact (lower _ _ _ H W)|apply same].
    - rewrite Z.mul_comm;apply mult_two;[apply same|exact B]. }
  revert ws;induction n as [|n I];intros [|w ws] T;
    try (destruct T as [L _];discriminate).
  - apply (step O w 0 1);[exact (proj2 T O (le_n _))|apply same|apply same].
  - destruct (strip_head _ _ _ _ _ T) as [W V];specialize (I ws V).
    rewrite point_step.
    destruct (pointRun _ _ _ _ _ _) as [s g]. exact (step _ _ _ _ W (proj1 I) (proj2 I)).
Qed.

Definition zero_at a d x p n ws :=
  Z.eqb (fst (pointRun (cap p) a d x (S p) (skipn (n-p) ws))) 0.
Theorem paid_point k a d x p c n ws R :
 (p<=n)%nat -> (p<=R)%nat -> (p<=c)%nat -> x mod bits d=a ->
 aligned k R n ws -> zero_at a d x p n ws=true ->
 atWord k a d x c p.
Proof.
  intros N P C E W J. apply word_to;[exact E|exact C|].
  pose proof (columns _ a d x _ _ _ _ P (restrict _ _ _ _ _ W N)) as U.
  unfold zero_at in J. destruct (pointRun _ _ _ _ _ _) as [s g]. cbn [fst] in J.
  apply Z.eqb_eq in J;subst s. destruct U as [M _].
  unfold close in M. rewrite Z.sub_0_l,Z.divide_opp_r in M.
  unfold atWord. change (bits (fee a d (S p)+p)|bits d*full k (S p) x).
  rewrite (sum_value _ _ _ _ _ E),concat. apply times_dvd;[apply Z.divide_refl|exact M].
Qed.

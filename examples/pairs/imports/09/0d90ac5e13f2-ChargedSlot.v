(* Use the two order estimates on actual translated coefficient lists. *)
From Stdlib Require Import Arith Lia ZArith List Classical_Prop.
Require Import TapeShift RowPolys NaturalOrder NoFreePair TwoPrices
  HighFactors SmallSlot PolynomialRows SplitRows OddCarry.
Open Scope Z_scope.

Definition diagonal k m p q :=
   forall z i,(i<m)%nat -> (poly k z|pairKey p q z i z).
Definition nontrivial p q := (exists z,read p z<>0) \/ (exists z,read q z<>0).
Definition slot i p := fun z=>key i z p.

Lemma displaced x a j :
  (bits (a*j)|(x+bits a-x)^Z.of_nat j).
Proof.
  replace (x+bits a-x) with (bits a) by ring. unfold bits.
  rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.divide_refl.
Qed.

Lemma moving_slot k m p q r : (0<k)%nat -> diagonal k m p q ->
  trace k (m-r) (slot r p) (slot r q).
Proof.
  intros K A a.
  destruct (deep_factor _ _ _ K (base k) (self k) (a*(m-r))) as [N L].
  exists N;intros n H P. exact (send _ _ _ _ _ _ _ _ _ (A (Z.of_nat n))
    (L n H P) (displaced _ a (m-r))).
Qed.
Lemma local_slot x s p q y r :
   (forall i,(i<s)%nat -> pairKey p q y i x=0) ->
   local x (s-r) (slot r p) (slot r q) y.
Proof.
  intros A a. apply (send p q y _ x s r _ 0).
  - intros i I;rewrite A by assumption;apply Z.divide_0_r.
  - apply Z.divide_0_r.
  - apply displaced.
Qed.
Lemma agrees_zero p : forall z,slot 0 p z=read p z.
Proof. intro z;apply base_key. Qed.

Theorem survives k b d m s p q x y :
   (2<=k)%nat -> endless k -> regular k b -> poly k x<>0 ->
   (d<k*S m)%nat -> (d+d<k*m+s)%nat ->
   (length p<=S d)%nat -> (length q<=S d)%nat ->
   nontrivial p q -> diagonal k (S m) p q ->
   exists r,(r<=s)%nat /\ pairKey p q y r x<>0.
Proof.
  intros K E B X D L P Q N H. apply NNPP;intro T.
  assert (Z0:forall i,(i<S s)%nat -> pairKey p q y i x=0).
  { intros i I. destruct (Z.eq_dec (pairKey p q y i x) 0);[assumption|].
    exfalso;apply T;exists i;split;auto;lia. }
  pose proof (moving_slot k _ _ _ 0 ltac:(lia) H) as H0.
  pose proof (moving_slot k _ _ _ 1 ltac:(lia) H) as H1.
  pose proof (local_slot _ _ _ _ _ 0 Z0) as J0.
  pose proof (local_slot _ _ _ _ _ 1 Z0) as J1.
  replace (S m-1)%nat with m in H1 by lia.
  replace (S s-1)%nat with s in J1 by lia.
  assert (U:trace k (S m) (read p) (read q)).
  { intros a;destruct (H0 a) as [l V]. exists l;intros j A C.
    specialize (V j A C). now rewrite !agrees_zero in V. }
  assert (V:local x (S s) (read p) (read q) y).
  { intro a;specialize (J0 a). now rewrite !agrees_zero in J0. }
  pose proof (two_orders k b x y m s d _ _ _ _ K D E B X
    (order p d P) (order q d Q) (slope p) (slope q) N U H1 V J1). lia.
Qed.

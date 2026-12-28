From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import LowTape ValueColumn LayerProbe.
(* Truncate coefficients only above the degree where all remaining terms
   are zero modulo the requested precision. Carry the base product along. *)
Definition stepper u p q := forall j,atC q j=bits (u*j)*atC p j.

Lemma on_one u : stepper u [1] [1].
Proof.
  intros [|j].
  - rewrite Nat.mul_0_r;reflexivity.
  - change (atC [] j=bits (u*S j)*atC [] j). rewrite void;ring.
Qed.

Lemma on_linear u a d i p q (f:stepper u p q) :
  stepper u (liftX a d i p) (liftX a (d+u) i q).
Proof.
  intros [|j].
  - rewrite !first,f. ring.
  - rewrite !ReadingLayer.next,!f,Nat.mul_succ_r,!concat. ring.
Qed.
Lemma product_stepper u a d i : stepper u (base a d i) (base a (d+u) i).
Proof. induction i;[apply on_one|apply on_linear;auto]. Qed.
Lemma row_stepper u k a d i : stepper u (headrow k a d i) (headrow k a (d+u) i).
Proof.
  induction i;[apply on_one|].
  intro j. cbn [headrow]. rewrite !blend_at,!scale_at.
  rewrite (on_linear u a d (S i) _ _ IHi j),(product_stepper u a d (S i) j). ring.
Qed.
Lemma base_tail a d i j : (bits (d*j)|atC (base a d i) j).
Proof.
  exists (atC (base a 0 i) j). rewrite Z.mul_comm. apply (product_stepper d a 0).
Qed.
Lemma row_tail k a d i j : (bits (d*j)|atC (headrow k a d i) j).
Proof.
  exists (atC (headrow k a 0 i) j). rewrite Z.mul_comm. apply (row_stepper d k a 0).
Qed.

Fixpoint crop (n m:nat) (p:tape) := match n,p with
 | S i,x::r=>Z.land x (cap m)::crop i m r
 | _,_=>[]
 end.

Lemma crop_inside m n p j (h:(j<n)%nat) :
   atC (crop n m p) j=Z.land (atC p j) (cap m).
Proof.
  revert p j h. induction n;intros p j h;[lia|].
  destruct p as [|x p].
  - change (atC [] j=Z.land (atC [] j) (cap m)). rewrite void. reflexivity.
  - destruct j as [|j];[reflexivity|exact (IHn p j ltac:(lia))].
Qed.
Lemma crop_outside m n p j (h:(n<=j)%nat) : atC (crop n m p) j=0.
Proof.
  revert p j h. induction n;intros p j h;[apply void|].
  destruct p as [|x p];[apply void|].
  destruct j as [|j];[lia|exact (IHn p j ltac:(lia))].
Qed.
Lemma approximates m n d p q (lo:(m<=d*n)%nat)
  (tail:forall j,(bits (d*j)|atC q j)) (same:rows_near m p q) :
  rows_near m (crop n m p) q.
Proof.
  intro j. destruct (lt_dec j n).
  - rewrite crop_inside by lia. apply mask_left,same.
  - rewrite crop_outside by lia. apply Z.divide_sub_r;[apply Z.divide_0_r|].
    apply (lower _ (d*j)%nat);[nia|auto].
Qed.

Fixpoint trace m n a d i (ws:list Z) : tape*tape :=
 match i with
 | O=>([1],liftX a d O [1])
 | S t=>
   let '(p,r):=trace m n a d t (tl ws) in
   (crop n m (blend (liftX a d i p) (scaled (hd 0 ws) r)),
    crop n m (liftX a d i r))
 end.

Lemma trace_ok m n k a d i ws (lo:(m<=d*n)%nat)
    (wt:SmallWeights.aligned k m i ws) :
    let '(p,r):=trace m n a d i ws in
    rows_near m p (headrow k a d i) /\ rows_near m r (base a d (S i)).
Proof.
  revert ws wt. induction i as [|t ih];intros ws wt.
  - cbn [trace]. split;apply same_rows.
  - destruct ws as [|w ws];[destruct wt as [e _];discriminate|].
    destruct (SmallWeights.strip_head _ _ _ _ _ wt) as [top below].
    specialize (ih _ below).
    cbn [trace tl hd]. destruct (trace _ _ _ _ t ws) as [p r].
    destruct ih as [u v].
    split.
    + apply (approximates _ _ _ _ _ lo);[apply row_tail|].
      cbn [headrow]. apply sum_rows;[apply lift_rows;auto|apply mult_rows;assumption].
    + apply (approximates _ _ _ _ _ lo);[apply base_tail|].
      change (rows_near m (liftX a d (S t) r) (liftX a d (S t) (base a d (S t)))).
      apply lift_rows;exact v.
Qed.

Definition measured (k:Z) m n a d :=
  fst (trace m n a d 145 (SmallWeights.table k m 145)).
Lemma measured_ok k m n a d (lo:(m<=d*n)%nat) :
    rows_near m (measured (Z.of_nat k) m n a d) (headrow k a d 145).
Proof.
  unfold measured.
  pose proof (trace_ok m n k a d _ _ lo (SmallWeights.certified k m 145)) as h.
  destruct (trace m n a d 145 _);apply h.
Qed.

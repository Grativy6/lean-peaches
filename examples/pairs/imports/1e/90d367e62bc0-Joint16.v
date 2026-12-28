From Stdlib Require Import Arith List Lia.
Require Import Covers16 Pieces16 Rates16 Cheap16 Ties16.
Import ListNotations.
Definition compatible i j k zs :=
   (i=0 \/ (j=0 /\ k=0)) /\ (j=0 \/ k=0 \/ zs=[]) /\
   forall x,In x zs -> forall y,In y zs -> tip x=tip y -> x=y.

Theorem consistent p v i j k zs : distinct p -> regular i j k zs ->
   winner p v (pieces i j k zs) -> compatible i j k zs.
Proof.
  intros h g [_ [e l]].
  destruct (paid_if _ _ _ _ _ _ (quote _ _ (proj1 (price _ _) l)) g e) as [a [b [c f]]].
  pose proof (unequal p h) as u. split;[lia|]. split.
  - destruct (Nat.eq_dec j 0) as [j0|j0];[now left|].
    destruct (Nat.eq_dec k 0) as [k0|k0];[right;now left|].
    right;right. destruct zs as [|x s];[reflexivity|].
    assert (t:tied p v) by (unfold tied;lia).
    exfalso. exact (clash p v x h t (proj1 g x (or_introl eq_refl)) (f x (or_introl eq_refl))).
  - intros x m y n r. apply (same_price p x y h (proj1 g _ m) (proj1 g _ n) r).
    now rewrite (f _ m),(f _ n).
Qed.

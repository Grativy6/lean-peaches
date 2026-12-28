From Stdlib Require Import ZArith Bool Lia Arith List.
Require Import SixBinary LastBit.
Require SixPrices SixSimple.
Open Scope Z_scope.
Import ListNotations.

Definition apparent d := exists x,(price d|F x) /\ (price d|g x).

Lemma lower i j x (le:(i<=j)%nat) (u:(price j|x)) : (price i|x).
Proof.
  destruct u as [k e]. exists (k*price (j-i)%nat). rewrite e.
  rewrite <-Z.mul_assoc. f_equal. unfold price.
  rewrite <-Z.pow_add_r by lia. f_equal;lia.
Qed.

Lemma near x (dv:(4096|g x)) : (2048|x-362).
Proof.
  apply (proj1 (SixPrices.isometry x 362 11)).
  change (price 11) with 2048. destruct dv as [t e].
  rewrite SixPrices.integral in e. change (SixPrices.half 362) with 1115879557787648.
  exists (t-544863065326). lia.
Qed.

Definition gap := [358;221;152;-37;26;-3].
Lemma formal x : F x=g x+2*poly gap x.
Proof. unfold F,base,g,gap;cbn [poly];ring. Qed.

Theorem candidate_price d : apparent d <-> (d<=11)%nat.
Proof.
  split.
  - intros [x [u v]]. destruct (le_dec d 11);[assumption|].
    assert (a:(4096|g x)) by (apply (lower 12%nat d);[lia|exact v]).
    assert (b:(4096|F x)) by (apply (lower 12%nat d);[lia|exact u]).
    destruct (near _ a) as [k h].
    destruct (diff gap x 362) as [j e].
    assert (t:(2048|poly gap x-poly gap 362)) by (exists (k*j);rewrite e,h;ring).
    destruct a as [q y], b as [r z], t as [p m].
    rewrite formal in z.
    change (poly gap 362) with (-18204616936448) in m.
    lia.
  - intro le. exists 362. split.
    + apply (lower d 11%nat);[exact le|].
      apply Z.mod_divide;[vm_compute;discriminate|vm_compute;reflexivity].
    + apply (lower d 11%nat);[exact le|].
      apply Z.mod_divide;[vm_compute;discriminate|vm_compute;reflexivity].
Qed.

From Stdlib Require Import List Arith ZArith Bool Lia PeanoNat.
Require Import PolynomialRows FitWord Cells20 Witness20 Panels20 Stair20
    OuterBits DeepPairs Twenty PermanentFit Nearest.
Import ListNotations.
Open Scope nat_scope.
Local Opaque P pass word.

Lemma singletons : forallb (fun i=>existsb (Z.eqb (bits i)) (map (mask 9) six)) first=true.
Proof. vm_compute;reflexivity. Qed.
Theorem every_one N l : good 6 N l <-> incl first l.
Proof.
  split.
  - intros G i I. pose proof singletons as T. rewrite forallb_forall in T.
    specialize (T _ I). apply existsb_exists in T as [a [A E]]. apply Z.eqb_eq in E;subst a.
    pose proof first_test as H. unfold challenge in H. apply Bool.andb_true_iff in H as [H _].
    destruct (edges 6 6 N l six G ltac:(lia) ltac:(lia) H (bits i) A) as [j [J [_ K]]].
    unfold digit,bits in K. rewrite Z.pow2_bits_eqb in K by lia. apply Z.eqb_eq in K.
    replace i with j by lia;easy.
  - intro S. exact (PermanentFit.more _ _ _ _ S (all_seven 6 N ltac:(lia))).
Qed.

Definition room d N W b := exists l, within l W /\ length l<=b /\ good d N l.
Definition price_ok d W b :=
  7<=W /\ (7<=b \/ (7<=d /\ 6<=b) \/ (17<=d /\ 15<=W /\ 5<=b)).

Lemma reach7 d N l W : 6<=d -> good d N l -> within l W -> 7<=W.
Proof.
  intros D G B. destruct (le_dec 7 W);[easy|].
  assert (T:decideZ d 6 8 N).
  { intros x y X Y U V E. apply (reduce 8 (target d) _ _ (Nat.le_max_l _ _)).
    apply (G _ _ X Y U V). intros i I. specialize (B i I).
    exact (bit_same _ _ _ i E ltac:(lia)). }
  apply (proj1 (staircase d 6 8 N D)) in T. change (8<=0) in T. lia.
Qed.

Theorem boundary d N W b : 6<=d -> (room d N W b <-> price_ok d W b).
Proof.
  intro D. split.
  - intros [l [A [B G]]]. pose proof (reach7 _ _ _ _ D G A) as R. split;[easy|].
    pose proof (proj1 (exact_cost d N b D) (ex_intro _ l (conj B G))) as M.
    unfold price in M. destruct (Nat.ltb_spec d 7);[lia|].
    destruct (Nat.ltb_spec d 17);[lia|].
    destruct (le_dec 6 b);[lia|]. destruct (le_dec 15 W);[lia|].
    assert (K:within l 15) by (intros i I;specialize (A i I);lia).
    pose proof (proj1 (nearest5 d N l ltac:(lia) K ltac:(lia)) G) as U.
    specialize (A _ (U 14 ltac:(do 4 right;left;easy))). lia.
  - intros [L [C|[[V C]|[V [T C]]]]].
    + exists first. split.
      * intros i I. apply in_seq in I;lia.
      * split;[exact C|exact (all_seven _ _ D)].
    + exists middle. split.
      * intros i I. apply in_seq in I;lia.
      * split;[exact C|exact (all_six _ _ V)].
    + exists five. split.
      * intros i I. unfold five in I;cbn [In] in I;lia.
      * split;[exact C|exact (all_five _ _ V)].
Qed.

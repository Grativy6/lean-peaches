From Stdlib Require Import Arith Lia PeanoNat.
Require Import ThreeCells SmallOdd Tickets64 Tickets128 Tickets256 Tickets512.
Require RowScale ShortPrice RivalBound.
Definition odd k := exists i,k=2*i+1.

Lemma top k n : 5<=k -> k<=1023 -> odd k -> RowScale.hit n k -> n<>2*k+1 ->
    Nat.divide (S n) (RowScale.common k/2).
Proof.
 intros lo hi o hit ne.
 destruct (le_dec k 63).
 - exfalso. apply ne. apply (small_all k ltac:(lia) o n). exact hit.
 - destruct (le_dec k 127).
   + apply (range64 k lo ltac:(lia) o n). exact (conj hit ne).
   + destruct (le_dec k 255).
     * apply (range128 k lo ltac:(lia) o n). exact (conj hit ne).
     * destruct (le_dec k 511).
       -- apply (range256 k lo ltac:(lia) o n). exact (conj hit ne).
       -- apply (range512 k lo ltac:(lia) o n). exact (conj hit ne).
Qed.

Lemma classify k n : 5<=k -> k<=1023 -> odd k ->
  (RowScale.hit n k <-> n=2*k+1 \/
    (2*k+1<n /\ Nat.divide (S n) (RowScale.common k/2) /\
       exists b,RowScale.ways n k=2^b)).
Proof.
 intros l h o. split.
 - intro x. destruct (Nat.eq_dec n (2*k+1));[auto|right].
   pose proof (proj1 (ShortPrice.half_count n k x)).
   split;[lia|]. split;[apply top;assumption|exact (proj2 x)].
 - intros [e|[lt [_ p]]].
   + subst n;apply RowScale.halfway.
   + split;[lia|exact p].
Qed.

Lemma cutoff k n : 5<=k -> odd k -> RowScale.hit n k ->
  n<>2*k+1 -> ~Nat.divide (S n) (RowScale.common k/2) -> 1025<=k.
Proof.
 intros lo o hit ne miss. destruct (le_dec k 1023).
 - exfalso. exact (miss (top k n lo l o hit ne)).
 - destruct o as [a e]. lia.
Qed.

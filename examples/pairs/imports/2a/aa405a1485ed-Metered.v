(* Local estimates used at a later power. Natural row and allowance,
   binary integer prices. These assumptions say nothing about the final
   ratio, the number of hits, or the threshold for all large allowances. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import WholeNumbers BitLength StretchAgain TwoScales.
Require FullBand RowScale OddArithmetic.

Definition paid (n k:nat) := FullBand.widthHit n k.
Definition other k n := (0<k)%nat /\ paid n k /\ n<>(2*k+1)%nat.
Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.

Record Counts : Prop := {
  small_row : forall k n, other k n -> (20<=k)%nat -> z n <2^511 ->
       exists u,0<=u /\ u^4<=1595^4*z n /\
           z k<=3*u^2+42*(bits (z n)*radius (z n));
  ordinary : forall k n, other k n -> 2^511<=z n -> 8*radius (z n)<=z k ->
       z k<=56*(bits (z n)*radius (z n)) /\
       exists a,0<=a /\ bound n k a /\ 8*a<=19*z k+56*(bits (z n)*radius (z n));
  moving : forall k n, other k n -> 2^511<=z n -> 8*radius (z n)<=z k ->
       exists a,0<=a /\ bound n k a /\ 200*a<=475*z k+1168*(bits (z n)*radius (z n))
}.

Theorem past k n (extra:other k n) : 3*(z k+1)<z n.
Proof.
  destruct extra as [pos [hit later]].
  destruct (le_dec n (3*(k+1)));[|lia].
  apply FullBand.warning in hit. pose proof (proj1 (FullBand.original k n pos l) hit). lia.
Qed.

Theorem long_row (data:Counts) k n (hit:other k n) (long:2^511<=z n) :
    first (z k) (z n) /\ second (z k) (z n).
Proof.
  set (K:=z k) in *. set (N:=z n) in *.
  pose proof (lot _ long) as [root [len rest]].
  destruct (Z_le_gt_dec (8*radius N) K) as [big|small].
  - assert (large:(20<=k)%nat) by (unfold K,radius in big;lia).
    destruct (ordinary data k n hit long big) as [cap [a [pos [upper fee]]]].
    pose proof (first_pass _ _ _ long large cap pos upper fee) as check.
    pose proof (first_limit (z k) (z n) ltac:(lia) long check) as step.
    destruct (moving data k n hit long big) as [d [free [room bill]]].
    split;[exact check|exact (second_pass k n d long large step free room bill)].
  - unfold second,first,radius in *;split;nia.
Qed.

Theorem long_price (data:Counts) k n (h:other k n) (long:2^511<=z n) :
    (z k)^2<144*z n.
Proof. apply second_limit;[lia|exact long|exact (proj2 (long_row data k n h long))]. Qed.

Theorem general (data:Counts) k n (h:other k n) : (z k)^2<broad*z n.
Proof.
  pose proof (past _ _ h).
  destruct (Z_lt_ge_dec (z n) (2^511)) as [small|large].
  - destruct (le_dec 20 k) as [s|short].
    + destruct (small_row data k n h s small) as [u [pos [cap fee]]].
      exact (short_limit (z k) (z n) u ltac:(lia) ltac:(lia) small pos cap fee).
    + unfold broad;nia.
  - pose proof (long_price data _ _ h ltac:(lia)). unfold broad;lia.
Qed.

Theorem front (data:Counts) k n (hit:other k n)
    (big:2^511<=z n \/ ticket broad 512<=z k) : (z k)^2<144*z n.
Proof.
  apply (long_price data _ _ hit). destruct big as [ok|ticket0];[assumption|].
  pose proof (proj1 (exact_ticket broad 512 (z k) ltac:(unfold broad;lia) ltac:(lia) ltac:(lia)) ticket0).
  pose proof (general data k n hit). unfold edge,broad in *;lia.
Qed.

Theorem basic (data:Counts) k n (pos:(0<k)%nat) (hit:paid n k) :
    n=(2*k+1)%nat \/ (3*(z k+1)<z n /\ (z k)^2<2^46*z n).
Proof.
  destruct (Nat.eq_dec n (2*k+1)) as [eq|ne];[left;exact eq|right].
  assert (late:other k n) by (unfold other;auto).
  split;[exact (past _ _ late)|pose proof (general data k n late);unfold broad in *;lia].
Qed.

Theorem improved (data:Counts) k n (hit:other k n)
    (big:2^511<=z n \/ 2^279<=z k) : (z k)^2<144*z n.
Proof.
  apply (front data _ _ hit).
  destruct big as [a|b];[left;assumption|right].
  apply (proj2 (exact_ticket broad 512 (z k) ltac:(unfold broad;lia) ltac:(lia) ltac:(lia))).
  unfold edge,broad. nia.
Qed.

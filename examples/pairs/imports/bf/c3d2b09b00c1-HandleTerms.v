From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
From Stdlib Require Import Bool.
Require Import FirstCatch PrimeWalk ColumnRead SixAddresses.
Require Import MenuBounds BlockReader TwoInRange RepeatedSwap.

Theorem empty_band p i (pr:D.prime p) (inside:i<2*p-1) g :
    ~ Nat.divide p (reading (2*p-1) g i).
Proof.
  pose proof (proj1 pr). unfold reading;rewrite B.gcd_test.
  rewrite (band p (2*p-1) i pr ltac:(lia) ltac:(lia) ltac:(lia)).
  intros [_ E];lia.
Qed.
Theorem two_cases :
  reading 12 77 5=11 /\ reading 12 77 6=77 /\
  reading 16 77 5=7 /\ reading 16 77 6=77.
Proof. vm_compute;repeat split. Qed.
Theorem one_value :
  clear 7 7 77 /\ clear 18 11 77 /\ reading 7 77 1=7 /\ reading 18 77 12=7.
Proof. vm_compute;repeat split. Qed.
Theorem detects n p g (h:target n p) : jump n g (n-p)=Nat.gcd g p.
Proof.
  destruct (B.divides p g (proj1 h)) as [d|d].
  - rewrite (recover _ _ _ (conj h d)).
    apply Nat.divide_antisym;[apply Nat.gcd_greatest;[easy|apply Nat.divide_refl]|apply Nat.gcd_divide_r].
  - destruct h as [pr [a b]]. unfold step in b.
    pose proof (upper n g (n-p) ltac:(lia)) as H. replace (n-(n-p)) with p in H by lia.
    apply Nat.divide_antisym.
    + apply Nat.gcd_greatest;[|exact H].
      apply Nat.divide_trans with (reading n g (S (n-p)));[|apply Nat.gcd_divide_l].
      unfold jump. generalize (reading n g (S (n-p))) (reading n g (n-p)).
      intros r s. exists (Nat.gcd s r). rewrite Nat.mul_comm;exact (eq_sym (rebuild s r)).
    + destruct (proj2 pr _ (Nat.gcd_divide_r g p)) as [e|e].
      * rewrite e;apply Nat.divide_1_l.
      * exfalso;apply d;rewrite <-e at 1;apply Nat.gcd_divide_l.
Qed.

Definition pays N L c := exists f t d R, length R<=c /\ names L t R /\ policy N f t d L.
Theorem ready_full (m:bool) : pays 23 (shelf m) (length (colors m)).
Proof.
  exists (pick m),(ink m),(decode m),(colors m).
  split;[easy|split;[apply good_names|apply fixed_policy]].
Qed.
Theorem general_swap j N c (lo:rim j<=N) (hi:N<boundary j) :
    (flex N (route 3 j) c <-> j+2<=c) /\ (flex N (route 2 j) c <-> j+1<=c).
Proof.
  destruct (recurring j) as [a b]. split;[exact (cost _ _ _ _ _ a lo hi)|exact (cost _ _ _ _ _ b lo hi)].
Qed.
Theorem start_rule j :
    boundary 0=7 /\ boundary (S j)=after (after (boundary j)) /\
    rim 0=4 /\ rim (S j)=boundary j.
Proof. repeat split. Qed.

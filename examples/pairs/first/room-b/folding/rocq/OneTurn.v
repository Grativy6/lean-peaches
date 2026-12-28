From Stdlib Require Import Arith Lia PeanoNat Bool.
Require Import Different MeetingBits.
Open Scope nat_scope.

Definition steady b c (P R G:nat->nat) :=
  P b<=c /\ forall i,b<=i->1<=R i /\ G i+P (i+1)+R i=P i+1.
Definition profile b c t (P R G:nat->nat) := forall i,b<=i ->
  P i=(if i<=?t then c else 0) /\ R i=(if i=?t then c+1 else 1) /\ G i=0.

Lemma cannot_rise b c P R G (q:steady b c P R G) i j (lo:b<=i) (hi:i<=j) :
    P j<=P i.
Proof.
  induction hi as [|j le ih];[lia|].
  pose proof (proj2 q j ltac:(lia)). replace (S j) with (j+1) by lia. lia.
Qed.

Theorem once b c t P R G (q:steady b c P R G) (time:b<=t) :
    R t=c+1 <-> profile b c t P R G.
Proof.
  split.
  - intros full i h.
    pose proof (cannot_rise _ _ _ _ _ q b i ltac:(lia) h) as ismall.
    pose proof (cannot_rise _ _ _ _ _ q b t ltac:(lia) time) as tsmall.
    destruct q as [start step]. pose proof (step t time). pose proof (step i h).
    destruct (Nat.lt_trichotomy i t) as [lt|[eq|gt]].
    + pose proof (cannot_rise _ _ _ _ _ (conj start step) (i+1) t ltac:(lia) ltac:(lia)).
      destruct (Nat.leb_spec i t),(Nat.eqb_spec i t);lia.
    + destruct (Nat.leb_spec i t),(Nat.eqb_spec i t);subst i;lia.
    + pose proof (cannot_rise _ _ _ _ _ (conj start step) (t+1) i ltac:(lia) ltac:(lia)).
      destruct (Nat.leb_spec i t),(Nat.eqb_spec i t);lia.
  - intro h. specialize (h t time). rewrite Nat.eqb_refl in h. tauto.
Qed.

(* For the independent model take the calibration at one depth only.
   The Lean specialization supplies it on the actual polynomial. *)
Definition calibration x (R:nat->nat) := R 7=3 <-> report x 7=sent.

Theorem ends x P R G (q:steady 4 2 P R G) (cal:calibration x R) :
  profile 4 2 7 P R G <-> x mod 128=78 \/ x mod 128=59.
Proof.
  rewrite <-(once 4 2 7 _ _ _ q ltac:(lia)).
  change (R 7=3 <-> x mod 128=78 \/ x mod 128=59).
  unfold calibration in cal. rewrite cal. unfold report.
  rewrite Nat.eqb_refl. destruct ((x mod 128 =? 78) || (x mod 128 =? 59)) eqn:e.
  - rewrite Bool.orb_true_iff,!Nat.eqb_eq in e;tauto.
  - rewrite Bool.orb_false_iff,!Nat.eqb_neq in e.
    destruct ((x mod 128 mod 32 =? 14) || (x mod 128 mod 32 =? 27));split;
      [discriminate|tauto|discriminate|tauto].
Qed.

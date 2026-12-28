From Stdlib Require Import Arith Lia.
Require RunNames.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition plusN (a b : nat) := a+b.
Definition nextN (a : nat) := S a.
Definition zero := 0.
Definition one := 1.
Definition slots (b : nat) := RunNames.power b.
Definition clip (k n : nat) := slots (Nat.min k n).

Definition Doubles : (nat -> nat) -> Prop :=
fun f => both (eqN (f zero) one)
  (allN (fun n => eqN (f (nextN n)) (plusN (f n) (f n))))
.

Definition AnchorLaw : Prop :=
Doubles slots
.

Definition PositiveLaw : Prop :=
allN (fun n => ltN zero (slots n))
.

Definition UniqueLaw : Prop :=
allMap (fun f => iffP (Doubles f) (allN (fun n => eqN (f n) (slots n))))
.

Definition PrefixLaw : Prop :=
allN (fun k => allMap (fun f =>
  iffP (both (eqN (f zero) one)
          (allN (fun n => implies (ltN n k)
            (eqN (f (nextN n)) (plusN (f n) (f n))))))
       (allN (fun i => implies (leN i k) (eqN (f i) (slots i))))))
.

Definition EscapeLaw : Prop :=
allN (fun k => both
  (allN (fun i => implies (leN i k) (eqN (clip k i) (slots i))))
  (ltN (clip k (nextN k)) (slots (nextN k))))
.

Definition SixLaw : Prop :=
both (eqN (slots 6) 64) (eqN (clip 5 6) 32)
.

Theorem anchor_law : AnchorLaw.
Proof. exact RunNames.radix_law. Qed.

Theorem positive_law : PositiveLaw.
Proof.
  intro n. unfold ltN, zero, slots, RunNames.power.
  induction n as [|n IH]; simpl; lia.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  unfold UniqueLaw, Doubles, allMap, allN, iffP, both, eqN, zero, one, nextN, plusN.
  intros f. split.
  - intros [base step] n. induction n as [|n IH].
    + exact base.
    + rewrite step,IH. symmetry. exact ((proj2 anchor_law) n).
  - intro h. split.
    + exact (h 0).
    + intro n. rewrite !h. exact ((proj2 anchor_law) n).
Qed.

Theorem prefix_law : PrefixLaw.
Proof.
  unfold PrefixLaw, allN, allMap, iffP, both, eqN, leN, ltN, nextN, zero, one, plusN, implies.
  intros k f. split.
  - intros [base step] i. induction i as [|i IH]; intro le.
    + exact base.
    + rewrite step by lia. rewrite IH by lia. symmetry. exact ((proj2 anchor_law) i).
  - intro h. split.
    + apply (h 0). lia.
    + intros i lt. rewrite (h i) by lia. rewrite (h (S i)) by lia.
      exact ((proj2 anchor_law) i).
Qed.

Theorem escape_law : EscapeLaw.
Proof.
  unfold EscapeLaw, allN, both, implies, leN, ltN, clip, nextN, eqN.
  intro k. split.
  - intros i le. now rewrite Nat.min_r by lia.
  - rewrite Nat.min_l by lia.
    pose proof (positive_law k) as p.
    pose proof (proj2 anchor_law k) as d.
    unfold eqN, RunNames.eqN, slots, nextN, plusN, ltN, zero in *. lia.
Qed.

Theorem six_law : SixLaw.
Proof. split; [exact RunNames.six_law|reflexivity]. Qed.

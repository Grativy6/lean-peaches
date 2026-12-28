From Stdlib Require Import ZArith Arith Lia.
Require PriceStarts.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition paid n x := PriceStarts.charge (Z.of_nat n) (Z.of_nat x).
Definition improved n := (PriceStarts.first<=Z.of_nat n)%Z.
Definition reported := PriceStarts.report.
Definition earlier n := (PriceStarts.old<=Z.of_nat n)%Z.
Definition previous := Z.to_nat PriceStarts.last.
Definition witness := Z.to_nat PriceStarts.witness.

Definition Below : nat -> nat -> Prop :=
fun n x => ltN (timesN (timesN 6 1024) x) n
.

Definition Protects : nat -> Prop :=
fun t => allN (fun n => allN (fun x => implies (leN t n)
  (implies (paid n x) (Below n x))))
.

Definition HandoffLaw : Prop :=
allN (fun a => allN (fun n => allN (fun x => implies (reported a n x) (paid n x))))
.

Definition OriginalLaw : Prop :=
allN (fun a => allN (fun n => allN (fun x => implies (reported a n x)
  (implies (earlier n) (Below n x)))))
.

Definition ImprovedLaw : Prop :=
allN (fun a => allN (fun n => allN (fun x => implies (reported a n x)
  (implies (improved n) (Below n x)))))
.

Definition PriceLaw : Prop :=
allN (fun t => iffP (Protects t) (improved t))
.

Definition BoundaryLaw : Prop :=
both (paid previous witness) (both (eqN (timesN (timesN 6 1024) witness) previous)
  (both (negP (improved previous)) (improved (nextN previous))))
.

Lemma less n x : Below n x <-> (6144*Z.of_nat x<Z.of_nat n)%Z.
Proof.
  unfold Below,ltN,timesN. rewrite Nat2Z.inj_lt, !Nat2Z.inj_mul. reflexivity.
Qed.

Theorem handoff_law : HandoffLaw.
Proof. exact PriceStarts.handoff. Qed.
Theorem original_law : OriginalLaw.
Proof.
  intros a n x R A. apply less,PriceStarts.strict;[|exact (handoff_law _ _ _ R)].
  unfold earlier,PriceStarts.old in A. unfold PriceStarts.first. lia.
Qed.
Theorem improved_law : ImprovedLaw.
Proof.
  intros a n x R A. apply less,PriceStarts.strict;[exact A|exact (handoff_law _ _ _ R)].
Qed.

Lemma left_end : Z.of_nat previous=PriceStarts.last.
Proof. unfold previous. apply Z2Nat.id;unfold PriceStarts.last;lia. Qed.
Lemma at_limit : Z.of_nat witness=PriceStarts.witness.
Proof. unfold witness. apply Z2Nat.id;unfold PriceStarts.witness;lia. Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  destruct PriceStarts.boundary as [A [B C]].
  unfold BoundaryLaw,both,paid,eqN,timesN,negP,improved,nextN.
  rewrite Nat2Z.inj_succ,left_end,at_limit. split;[easy|]. split.
  - apply Nat2Z.inj. rewrite !Nat2Z.inj_mul,left_end,at_limit. exact B.
  - lia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intro t. split.
  - intro T. destruct boundary_law as [A [B [C D]]].
    unfold improved. destruct (Z_le_gt_dec PriceStarts.first (Z.of_nat t)) as [L|L];[easy|].
    assert (K:t<=previous).
    { apply Nat2Z.inj_le. rewrite left_end. pose proof (proj2 (proj2 PriceStarts.boundary)). lia. }
    pose proof (T _ _ K A) as R. unfold Below,ltN in R. unfold eqN in B. lia.
  - intros L n x E H. unfold leN in E. unfold improved in L.
    apply less,PriceStarts.strict;[lia|exact H].
Qed.

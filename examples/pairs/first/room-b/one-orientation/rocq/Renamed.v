From Stdlib Require Import List Bool Arith Lia.
Require Readers Neighbour Places Names CutAnswer NamedPrice.
Open Scope nat_scope.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition Labels := Neighbour.Labels.
Definition fixed (n:nat) : Neighbour.Labels.
Proof.
  refine {| Neighbour.V:=Places.ix n; Neighbour.eqV:=_; Neighbour.names:=Places.indices n;
            Neighbour.once:=Places.unique n; Neighbour.every:=Places.listed n |}.
  intros i j. destruct (Nat.eq_dec (Places.num i) (Places.num j)).
  - left;now apply Places.ext.
  - right;congruence.
Defined.
Definition every (p:Neighbour.Labels->Prop) := forall L,p L.
Definition size L := length (Neighbour.names L).
Definition live := Names.active_pair.
Definition free := Names.free.
Definition four := Names.all_four.
Definition plan := NamedPrice.budget.

Definition Thresholds : Labels -> nat -> Prop :=
fun L n => both (iffP (live L) (leN 7 n))
  (both (iffP (free L) (leN 8 n)) (iffP (four L) (leN 8 n)))
.

Definition SharpLaw : Prop :=
allN (fun n => Thresholds (fixed n) n)
.

Definition RenamingLaw : Prop :=
every (fun L => Thresholds L (size L))
.

Definition SharedLaw : Prop :=
every (fun L => iffP (plan L 1) (ltN (size L) 7))
.

Definition BitLaw : Prop :=
every (fun L => iffP (plan L 2) (leN (size L) 7))
.

Definition FourTagsLaw : Prop :=
every (fun L => allN (fun m => implies (leN 8 (size L))
    (implies (plan L m) (leN 4 m))))
.

Theorem renaming_law : RenamingLaw.
Proof.
  intro L;exact (conj (CutAnswer.activity L)
                  (conj (CutAnswer.freedom L) (CutAnswer.all_answers L))).
Qed.
Theorem sharp_law : SharpLaw.
Proof.
  intro n. replace n with (size (fixed n)) at 2.
  - apply renaming_law.
  - apply Places.count.
Qed.
Theorem shared_law : SharedLaw.
Proof. exact NamedPrice.one_iff. Qed.
Theorem bit_law : BitLaw.
Proof. exact NamedPrice.two_iff. Qed.
Theorem four_tags_law : FourTagsLaw.
Proof. exact NamedPrice.at_least_four. Qed.

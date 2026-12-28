From Stdlib Require Import List Arith Bool Lia ZArith.
Require OriginalLoss HeadDegree DepthWords.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition noRow : Prop := False.
Definition cell (k q d w:nat) (r:Z) := d=q /\ (Z.of_nat k mod DepthWords.size w = r)%Z.
Definition reports k q n := OriginalLoss.loss k 138 q n.
Definition agrees (p x y:nat) :=
  (Z.of_nat x mod DepthWords.size p=Z.of_nat y mod DepthWords.size p)%Z.

Definition Found : nat -> nat -> Prop :=
fun k q =>
  either (cell k q 8 9 187) (
  either (cell k q 8 9 206) (
  either (cell k q 8 9 315) (
  either (cell k q 8 9 334) (
  either (cell k q 9 11 1102) (
  either (cell k q 9 11 1614) (
  either (cell k q 9 10 571) (
  either (cell k q 10 13 78) (
  either (cell k q 10 13 6222) (
  either (cell k q 11 15 10318) (
  either (cell k q 11 15 18510) (
  either (cell k q 12 17 26702) (
  either (cell k q 12 17 59470) (
  either (cell k q 13 18 125006) (
  either (cell k q 70 76 26589047229808068520014) (
  either (cell k q 70 76 45478513161286649374798) (
  either (cell k q 70 76 64367979092765230229582) (
  either (cell k q 72 74 1745151667409802762299) (
  either (cell k q 72 74 6467518150279447975995) (
  either (cell k q 72 74 15912251116018738403387) (noRow))))))))))))))))))))
.

Definition EveryLaw : Prop :=
allN (fun k => allN (fun q => implies (leN 8 q) (allN (fun n =>
 iffP (reports k q n)
 (either (both (Found k q) (eqN n 2)) (both (negP (Found k q)) (eqN n 0)))))))
.

Definition SingleLaw : Prop :=
allN (fun k => allN (fun q => allN (fun r => implies (leN 8 q) (implies (leN 8 r)
  (implies (reports k q 2) (implies (reports k r 2) (eqN q r)))))))
.

Definition ClearLaw : Prop :=
allN (fun k => allN (fun q => implies (either (both (leN 14 q) (leN q 69)) (leN 73 q))
 (reports k q 0)))
.

Definition Selects : nat -> Prop :=
fun p => allN (fun k => allN (fun l => allN (fun q => allN (fun r =>
  implies (agrees p k l) (implies (leN 8 q) (implies (leN 8 r)
  (implies (reports k q 2) (implies (reports l r 2) (eqN q r)))))))))
.

Definition Decides : nat -> Prop :=
fun p => allN (fun k => allN (fun l => implies (agrees p k l)
  (allN (fun q => implies (leN 8 q) (allN (fun n => iffP (reports k q n) (reports l q n)))))))
.

Definition LocationLaw : Prop :=
allN (fun p => iffP (Selects p) (leN 18 p))
.

Definition RecordLaw : Prop :=
allN (fun p => iffP (Decides p) (leN 76 p))
.

Fixpoint unpack (k q:nat) (xs:list DepthWords.code) := match xs with
 | nil => False
 | a::ys => cell k q (DepthWords.whenAt a) (DepthWords.width a) (DepthWords.tail a) \/ unpack k q ys
 end.
Lemma table k q : Found k q <-> DepthWords.marked (Z.of_nat k) q=true.
Proof.
  change (unpack k q DepthWords.book <-> DepthWords.marked (Z.of_nat k) q=true).
  unfold DepthWords.marked. generalize DepthWords.book.
  intro xs. induction xs as [|a xs ih];[cbn;intuition discriminate|].
  cbn [unpack existsb]. rewrite orb_true_iff,andb_true_iff,ih,Nat.eqb_eq.
  unfold cell,DepthWords.hits. rewrite Z.eqb_eq. reflexivity.
Qed.

Theorem every_law : EveryLaw.
Proof.
  intros k q a n. unfold reports,iffP,either,both,negP,eqN.
  rewrite (OriginalLoss.universal _ _ _ a),table. unfold DepthWords.tag.
  destruct (DepthWords.marked (Z.of_nat k) q);intuition discriminate.
Qed.

Lemma full k q n (h:8<=q) : reports k q n <-> n=DepthWords.charge (Z.of_nat k) q.
Proof.
  unfold reports, DepthWords.charge.
  rewrite DepthWords.same. exact (OriginalLoss.universal k q n h).
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros k q r l h a b. apply (DepthWords.at_most_one (Z.of_nat k)).
  - symmetry;apply (full _ _ _ l);assumption.
  - symmetry;apply (full _ _ _ h);assumption.
Qed.

Theorem clear_law : ClearLaw.
Proof.
  intros k q gap. unfold either,both,leN in gap.
  apply (proj2 (every_law k q ltac:(unfold leN;lia) 0)).
  right;split;[unfold negP,Found,either,cell,noRow;lia|reflexivity].
Qed.

Theorem location_law : LocationLaw.
Proof.
  intro p. unfold iffP,leN. rewrite <-DepthWords.depth_price.
  split;intros h k l q r a b c u v;apply (h k l q r a b c).
  - apply (full _ _ _ b);symmetry;assumption.
  - apply (full _ _ _ c);symmetry;assumption.
  - symmetry;apply (full _ _ _ b);assumption.
  - symmetry;apply (full _ _ _ c);assumption.
Qed.

Theorem record_law : RecordLaw.
Proof.
  intro p. unfold iffP,leN. rewrite <-DepthWords.whole_price.
  split.
  - intros h k l a q lo. pose proof (h k l a q lo (DepthWords.charge (Z.of_nat k) q)) as u.
    apply (full _ _ _ lo). apply (proj1 u). apply (full _ _ _ lo). reflexivity.
  - intros h k l a q lo n. unfold iffP. rewrite (full k q n lo),(full l q n lo),(h k l a q lo).
    reflexivity.
Qed.

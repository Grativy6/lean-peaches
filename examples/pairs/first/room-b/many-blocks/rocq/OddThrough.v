From Stdlib Require Import Arith PeanoNat Lia ZArith.
Require RowScale SurveyRows LowWindow.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition oddK k := exists m,k=2*m+1.
Definition warns := RowScale.hit.
Definition reads := RowScale.ways.
Definition passes d x := Nat.divide (2^d) x.
Definition edge := Z.to_nat 0xfe46f7ee8b9d84ab80db2c3ac34dfaf291e684de9944981d9063ed1adfc7db87484%Z.

Definition SurveyLaw : Prop :=
allN (fun k => allN (fun n => implies (leN 5 k) (implies (leN k 137)
  (implies (oddK k) (iffP (warns n k) (eqN n (nextN (timesN 2 k))))))))
.

Definition EdgeLaw : Prop :=
allN (fun n => implies (leN n edge) (iffP (passes 274 (reads n 137))
  (either (eqN n 275) (eqN n edge))))
.

Definition RejectionLaw : Prop :=
negP (warns edge 137)
.

Theorem survey_law : SurveyLaw.
Proof.
  intros k n lo hi odd. unfold iffP,eqN,nextN,timesN,warns.
  rewrite <-Nat.add_1_r. exact (SurveyRows.only k n lo hi odd).
Qed.

(* Match the bit count and row symbolically. Expanding 2^274 into
   a unary natural to compare two different input widths is impractical. *)
Lemma read_at d : d=2*137 ->
  allN (fun n => implies (leN n edge) (iffP (passes d (reads n 137))
    (either (eqN n 275) (eqN n edge)))).
Proof. intros ->. exact LowWindow.at_edge. Qed.

Lemma rejection_at x : x=edge -> negP (warns x 137).
Proof. intros ->. exact LowWindow.rejected. Qed.

Local Opaque passes edge warns.
Theorem edge_law : EdgeLaw.
Proof. apply read_at. reflexivity. Qed.

Theorem rejection_law : RejectionLaw.
Proof. apply rejection_at. reflexivity. Qed.

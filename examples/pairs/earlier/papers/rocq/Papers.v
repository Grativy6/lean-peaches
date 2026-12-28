From Stdlib Require Import Arith Bool ZArith.
Require Import PieFair Fair Columns Counting Edition Middle Names Density.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allZ (p:Z->Prop) := forall n,p n.
Definition allR (p:Row->Prop) := forall u,p u.
Definition allH (p:Head->Prop) := forall u,p u.
Definition allP (p:Press->Prop) := forall u,p u.
Definition allF (p:Line->Prop) := forall u,p u.
Definition implies (a b:Prop) := a->b.
Definition both (a b:Prop) := a /\ b.
Definition either (a b:Prop) := a \/ b.
Definition iffP (a b:Prop) := a<->b.
Definition ltN (a b:nat) := a<b.
Definition leN (a b:nat) := a<=b.
Definition eqN (a b:nat) := a=b.
Definition eqZ (a b:Z) := a=b.
Definition leZ (a b:Z) := (a<=b)%Z.
Definition inject := Z.of_nat.
Definition zeroI := 0%Z.
Definition plus := Z.add.
Definition add := Nat.add.
Definition times := Nat.mul.
Definition twice (a:nat) := 2*a.
Definition other i j := i mod 2<>j mod 2.
Definition leftNote k t := first k (ledger k t).
Definition rightNote k t := second k (ledger k t).
Definition hasRank p q n y := exists x,x<n /\ label (combine p q) x=y.
Definition smaller := Nat.min.

Definition PublicLaw : Prop :=
allN (fun n => allR (fun R => allR (fun X => allR (fun Y =>
  implies (Fits n R X)
  (implies (Fits n R Y)
  (allN (fun i => allN (fun j =>
  implies (ltN i n)
  (implies (ltN j n)
  (iffP (eqZ (plus (X i) (X j)) (plus (Y i) (Y j))) (either (other i j) (eqZ (X 0) (Y 0)))))))))))))
.
Definition StallLaw : Prop :=
allN (fun n => allR (fun R => allR (fun X => allR (fun Y =>
  implies (Fits n R X)
  (implies (Fits n R Y)
  (allN (fun i =>
  implies (ltN i n)
  (iffP (eqZ (X i) (Y i)) (eqZ (X 0) (Y 0))))))))))
.
Definition SegmentLaw : Prop :=
allN (fun n => allR (fun R => allZ (fun u => allZ (fun w => allZ (fun z =>
  implies (feasible n R u)
  (implies (feasible n R w)
  (implies (leZ u z)
  (implies (leZ z w)
  (feasible n R z)))))))))
.
Definition RangeLaw : Prop :=
allN (fun k => allZ (fun z =>
  iffP (feasible 6 (sign k) z) (both (leZ zeroI z) (leZ z (plus (inject k) (inject k))))))
.
Definition FitLaw : Prop :=
allN (fun k => allN (fun t =>
  implies (leN t (twice k))
  (Fits 6 (sign k) (ledger k t))))
.
Definition HeadlinesLaw : Prop :=
allN (fun k =>
  implies (ltN 0 k)
  (both (quiet (add (twice k) 1) k (leftNote k))
    (quiet (add (twice k) 1) k (rightNote k))))
.
Definition RevealLaw : Prop :=
allN (fun k => allR (fun X =>
  implies (Fits 6 (sign k) X)
  (iffP (both (eqN (first k X) 0) (eqN (second k X) 0)) (allN (fun i =>
  implies (ltN i 6)
  (eqZ (X i) (inject k)))))))
.
Definition WindowLaw : Prop :=
allN (fun n => allN (fun k => allF (fun f =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (legal n k f)
  (quiet n k (label f)))))))
.
Definition CutsLaw : Prop :=
allN (fun n => allN (fun k => allF (fun f =>
  implies (quiet n k (label f))
  (implies (internal n f)
  (legal n k f)))))
.
Definition NamesLaw : Prop :=
allN (fun n => allN (fun k => allH (fun v =>
  implies (ltN 0 k)
  (implies (leN k n)
  (iffP (rewriteable n k v) (both (ordered n v) (quiet n k v)))))))
.
Definition JointLaw : Prop :=
allP (fun p => allN (fun q => allN (fun x => allN (fun y =>
  iffP (eqN (label (combine p q) x) (label (combine p q) y)) (indist p q x y)))))
.
Definition RanksLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allP (fun p => allN (fun y =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (valid n k q p)
  (iffP (hasRank p q n y) (ltN y (groups p q n))))))))))
.
Definition PrintLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q =>
  valid n k q (edition n k))))
.
Definition ReachLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allN (fun d => allN (fun r =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (eqN (slots n k) (add (times d k) r))
  (implies (ltN r k)
  (eqN (groups (edition n k) q n) (add 1 (add (times d (smaller k q)) (smaller r q))))))))))))
.
Definition PriceLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allN (fun d => allN (fun r => allN (fun t =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (eqN (slots n k) (add (times d k) r))
  (implies (ltN r k)
  (iffP (reach n k q t) (leN t (add 1 (add (times d (smaller k q)) (smaller r q))))))))))))))
.
Definition MiddleLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allN (fun x =>
  implies (leN 2 k)
  (implies (leN k n)
  (implies (ltN x n)
  (iffP (isolates n k q x) (both (leN 2 q)
    (both (leN k x)
    (ltN (add x k) n))))))))))
.
Definition DensityLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allF (fun f =>
  implies (ltN 0 k)
  (iffP (assemble n k q f) (both (anchored n k f) (density k q f)))))))
.

Theorem public_law : PublicLaw.
Proof. exact PieFair.pair_iff. Qed.
Theorem stall_law : StallLaw.
Proof. exact PieFair.stall_iff. Qed.
Theorem segment_law : SegmentLaw.
Proof. exact PieFair.segment. Qed.
Theorem range_law : RangeLaw.
Proof. exact Fair.limit. Qed.
Theorem fit_law : FitLaw.
Proof. exact Fair.works. Qed.
Theorem headlines_law : HeadlinesLaw.
Proof. exact Middle.papers. Qed.
Theorem reveal_law : RevealLaw.
Proof. exact Fair.both_low. Qed.
Theorem window_law : WindowLaw.
Proof. exact Columns.quiet_of. Qed.
Theorem cuts_law : CutsLaw.
Proof. exact Columns.legal_of. Qed.
Theorem names_law : NamesLaw.
Proof. exact Names.rename. Qed.
Theorem joint_law : JointLaw.
Proof. exact Columns.joined. Qed.
Theorem ranks_law : RanksLaw.
Proof. exact Counting.ranks. Qed.
Theorem print_law : PrintLaw.
Proof. exact Edition.printed. Qed.
Theorem reach_law : ReachLaw.
Proof. exact Edition.exact_count. Qed.
Theorem price_law : PriceLaw.
Proof. exact Edition.maximum. Qed.
Theorem middle_law : MiddleLaw.
Proof. exact Middle.core. Qed.
Theorem density_law : DensityLaw.
Proof. exact Density.density_iff. Qed.

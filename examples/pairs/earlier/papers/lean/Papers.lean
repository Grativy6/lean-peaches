import Middle
import Names
import Density
namespace Papers
open PieFair Columns TwoPages
def allN (p : Nat → Prop) := ∀ n,p n
def allZ (p : Int → Prop) := ∀ n,p n
def allR (p : Row → Prop) := ∀ u,p u
def allH (p : Head → Prop) := ∀ u,p u
def allP (p : Press → Prop) := ∀ u,p u
def allF (p : Line → Prop) := ∀ u,p u
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def ltN (a b : Nat) := a<b
def leN (a b : Nat) := a≤b
def eqN (a b : Nat) := a=b
def eqZ (a b : Int) := a=b
def leZ (a b : Int) := a≤b
def inject (a : Nat) : Int := a
def zeroI : Int := 0
def plus (a b : Int) := a+b
def add (a b : Nat) := a+b
def times (a b : Nat) := a*b
def twice (a : Nat) := 2*a
def other (i j : Nat) := i%2 ≠ j%2
def leftNote (k t : Nat) := first k (ledger k t)
def rightNote (k t : Nat) := second k (ledger k t)
def hasRank (p : Press) (q n y : Nat) := ∃ x < n, label (combine p q) x = y
def smaller (a b : Nat) := min a b

def PublicLaw : Prop :=
allN (fun n => allR (fun R => allR (fun X => allR (fun Y =>
  implies (Fits n R X)
  (implies (Fits n R Y)
  (allN (fun i => allN (fun j =>
  implies (ltN i n)
  (implies (ltN j n)
  (iffP (eqZ (plus (X i) (X j)) (plus (Y i) (Y j))) (either (other i j) (eqZ (X 0) (Y 0)))))))))))))
def StallLaw : Prop :=
allN (fun n => allR (fun R => allR (fun X => allR (fun Y =>
  implies (Fits n R X)
  (implies (Fits n R Y)
  (allN (fun i =>
  implies (ltN i n)
  (iffP (eqZ (X i) (Y i)) (eqZ (X 0) (Y 0))))))))))
def SegmentLaw : Prop :=
allN (fun n => allR (fun R => allZ (fun u => allZ (fun w => allZ (fun z =>
  implies (feasible n R u)
  (implies (feasible n R w)
  (implies (leZ u z)
  (implies (leZ z w)
  (feasible n R z)))))))))
def RangeLaw : Prop :=
allN (fun k => allZ (fun z =>
  iffP (feasible 6 (sign k) z) (both (leZ zeroI z) (leZ z (plus (inject k) (inject k))))))
def FitLaw : Prop :=
allN (fun k => allN (fun t =>
  implies (leN t (twice k))
  (Fits 6 (sign k) (ledger k t))))
def HeadlinesLaw : Prop :=
allN (fun k =>
  implies (ltN 0 k)
  (both (quiet (add (twice k) 1) k (leftNote k))
    (quiet (add (twice k) 1) k (rightNote k))))
def RevealLaw : Prop :=
allN (fun k => allR (fun X =>
  implies (Fits 6 (sign k) X)
  (iffP (both (eqN (first k X) 0) (eqN (second k X) 0)) (allN (fun i =>
  implies (ltN i 6)
  (eqZ (X i) (inject k)))))))
def WindowLaw : Prop :=
allN (fun n => allN (fun k => allF (fun f =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (legal n k f)
  (quiet n k (label f)))))))
def CutsLaw : Prop :=
allN (fun n => allN (fun k => allF (fun f =>
  implies (quiet n k (label f))
  (implies (internal n f)
  (legal n k f)))))
def NamesLaw : Prop :=
allN (fun n => allN (fun k => allH (fun v =>
  implies (ltN 0 k)
  (implies (leN k n)
  (iffP (rewriteable n k v) (both (ordered n v) (quiet n k v)))))))
def JointLaw : Prop :=
allP (fun p => allN (fun q => allN (fun x => allN (fun y =>
  iffP (eqN (label (combine p q) x) (label (combine p q) y)) (indist p q x y)))))
def RanksLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allP (fun p => allN (fun y =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (valid n k q p)
  (iffP (hasRank p q n y) (ltN y (groups p q n))))))))))
def PrintLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q =>
  valid n k q (edition n k))))
def ReachLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allN (fun d => allN (fun r =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (eqN (slots n k) (add (times d k) r))
  (implies (ltN r k)
  (eqN (groups (edition n k) q n) (add 1 (add (times d (smaller k q)) (smaller r q))))))))))))
def PriceLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allN (fun d => allN (fun r => allN (fun t =>
  implies (ltN 0 k)
  (implies (leN k n)
  (implies (eqN (slots n k) (add (times d k) r))
  (implies (ltN r k)
  (iffP (reach n k q t) (leN t (add 1 (add (times d (smaller k q)) (smaller r q))))))))))))))
def MiddleLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allN (fun x =>
  implies (leN 2 k)
  (implies (leN k n)
  (implies (ltN x n)
  (iffP (isolates n k q x) (both (leN 2 q)
    (both (leN k x)
    (ltN (add x k) n))))))))))
def DensityLaw : Prop :=
allN (fun n => allN (fun k => allN (fun q => allF (fun f =>
  implies (ltN 0 k)
  (iffP (assemble n k q f) (both (anchored n k f) (density k q f)))))))

theorem public_law : PublicLaw := by
  intro _ _ _ _ h g _ _ i j; exact PieFair.pair_iff h g i j
theorem stall_law : StallLaw := by
  intro _ _ _ _ h g; exact PieFair.stall_iff h g
theorem segment_law : SegmentLaw := by
  intro _ _ _ _ _; exact TwoPages.segment
theorem range_law : RangeLaw := by
  intro k z; unfold plus inject; rw [show (k : Int)+k=2*k by omega]; exact TwoPages.range_iff k z
theorem fit_law : FitLaw := by
  intro _ _; exact TwoPages.works
theorem headlines_law : HeadlinesLaw := by
  intro _; exact Columns.papers
theorem reveal_law : RevealLaw := by
  intro _ _; exact TwoPages.both_low
theorem window_law : WindowLaw := by
  intro _ _ _; exact Columns.quiet_of
theorem cuts_law : CutsLaw := by
  intro _ _ _; exact Columns.legal_of
theorem names_law : NamesLaw := by
  intro _ _ _; exact Columns.rename
theorem joint_law : JointLaw := by
  exact Columns.joined
theorem ranks_law : RanksLaw := by
  intro _ _ _ _ y a b c; exact Columns.ranks a b c y
theorem print_law : PrintLaw := by
  exact Columns.printed
theorem reach_law : ReachLaw := by
  intro _ _ _ _ _; exact Columns.exact_count
theorem price_law : PriceLaw := by
  intro _ _ _ _ _ _; exact Columns.maximum
theorem middle_law : MiddleLaw := by
  intro _ _ _ _; exact Columns.core
theorem density_law : DensityLaw := by
  intro _ _ _ _; exact Columns.density_iff
end Papers

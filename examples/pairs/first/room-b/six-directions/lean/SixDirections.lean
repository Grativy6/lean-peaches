import Turns
open Stripes.Phase Window.Settling Window.Roots Polynomial
open scoped Classical
noncomputable section

namespace SixDirections

def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def nextN (a : Nat) := a+1
def tally (k n : Nat) := (overC k).roots.toFinset.card=n
def axis := Six.onAxis
def alternating (k : Nat) := F k (-1)=(if k%2=0 then (k.factorial:ℂ) else 0)
def above := ∀ x : ℝ, 0<Six.g x
def certificate := Six.a X*Six.test ℤ+Six.b X*(Six.test ℤ).derivative=(8331256:ℤ[X])
def firstDigit :=
  ∀ x : ℤ, (cleared 6).eval x=Six.g x+2*(358+221*x+152*x^2-37*x^3+26*x^4-3*x^5)
def onePath := ∃! x : ℤ_[2], Six.g x=0
def price (n : Nat) := ∀ x y : ℤ, 2^n∣Six.half x-Six.half y ↔ 2^n∣x-y
def oneEnding (n m : Nat) := ∃ u : ℤ, 0≤u ∧ u<2^n ∧ ∀ x : ℤ,
  2^m∣Six.g x ↔ 2^n∣x-u
def actual (d : Nat) := (places 6).card+d=6
def separation (n m : Nat) := (Six.test ℤ_[2]).roots.toFinset.card=n ∧ n+m=6

def OriginalLaw : Prop :=
allN (fun k => tally k k)

def AxisLaw : Prop :=
allN (fun k => axis k)

def CenterLaw : Prop :=
allN (fun k => alternating k)

def PositiveLaw : Prop :=
above

def BezoutLaw : Prop :=
certificate

def ReductionLaw : Prop :=
firstDigit

def UniqueLaw : Prop :=
onePath

def PrecisionLaw : Prop :=
allN (fun n => price n)

def WidthLaw : Prop :=
allN (fun n => oneEnding n (nextN n))

def CensusLaw : Prop :=
actual 0

def MissingLaw : Prop :=
separation 1 5

theorem original_law : OriginalLaw := by
  exact Stripes.Phase.distinct_complex

theorem axis_law : AxisLaw := by
  exact Six.axis

theorem center_law : CenterLaw := by
  intro k
  exact (Six.alternating k).1

theorem positive_law : PositiveLaw := by
  exact Six.no_real

theorem bezout_law : BezoutLaw := by
  exact Six.bezout ℤ

theorem reduction_law : ReductionLaw := by
  exact Six.mod_two_exact

theorem unique_law : UniqueLaw := by
  exact Six.exactly_one

theorem precision_law : PrecisionLaw := by
  intro n x y
  exact Six.isometry x y n

theorem width_law : WidthLaw := by
  exact Six.two_at_a_time

theorem census_law : CensusLaw := by
  exact Six.family_binary_count

theorem missing_law : MissingLaw := by
  exact ⟨Six.single,rfl⟩

end SixDirections

import OldOrders
import Mathlib.Tactic.IntervalCases
noncomputable section
namespace OldReports
open OldLattice OldFineGrid OldLens OldCommonCell OldSamePoint OldMotionArc OldGlide OldOneMotion OldOrders
set_option maxHeartbeats 5000000

def Drop (j : Int) := j=(1688103492) ∨
  j=(1688120942) ∨
  j=(-173205632) ∨
  j=(-173203028) ∨
  j=(-173199416) ∨
  j=(1689405784) ∨
  j=(-172432140)

def display (j : Int) : Bool :=
  if j=(1688103492) then false else
  if j=(1688120942) then false else
  if j=(-173205632) then false else
  if j=(-173203028) then false else
  if j=(-173199416) then false else
  if j=(1689405784) then false else
  if j=(-172432140) then false else true

theorem display_law (j : Int) : display j = true ↔ ¬Drop j := by
  simp [display,Drop]

theorem safe_law : Clean display := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem retain_law (n : Nat) (bound : n ≤ 6) (i : Int) (odd : ∃ j : Int, i=2*j-1 ∨ i=2*j+1) :
    display (i*10^(6-n)) = true := by
  rw [display_law]
  obtain ⟨j,h⟩ := odd
  unfold Drop
  interval_cases n <;> norm_num <;> omega

theorem odd_law (x u : K) (same : Same display x u)
    (n : Nat) (bound : n ≤ 6) (i : Int) (odd : ∃ j : Int, i=2*j-1 ∨ i=2*j+1) :
    (2*10^n*x ≤ i ↔ 2*10^n*u ≤ i) ∧ (i ≤ 2*10^n*x ↔ i ≤ 2*10^n*u) := by
  have h : 0<2*(10:ℝ)^n := by positivity
  have e := threshold_law n bound i
  obtain ⟨a,b⟩ := same _ (.inl (retain_law n bound i odd))
  constructor
  · rw [←e,mul_le_mul_iff_right₀ h,mul_le_mul_iff_right₀ h];exact a
  · rw [←e,mul_le_mul_iff_right₀ h,mul_le_mul_iff_right₀ h];exact b

theorem reading_law (x u : K) (same : Same display x u) : SameReadings x u := by
  intro n bound i
  have a := (odd_law x u same n bound (2*i-1) ⟨i,.inl rfl⟩).2
  have b := (odd_law x u same n bound (2*i+1) ⟨i,.inr rfl⟩).1
  push_cast at a b
  exact and_congr a b

theorem earlier_ellipse_law :
    0 < disc original ∧ det original ≠ 0 ∧ disc rival < 0 ∧ det rival ≠ 0 ∧
    ∃ f g : K → K, Continuous f ∧ Continuous g ∧ Rising 0 1 f ∧ Rising 0 1 g ∧
      ∀ t : K, 0 ≤ t → t ≤ 1 → OldCommonCell.eval rival (f t) (g t)=0 ∧
        SameReadings (posX t) (f t) ∧ SameReadings (posY t) (g t) ∧
        abs (posX t-f t)<2/2000000 ∧ abs (posY t-g t)<2/2000000 := by
  obtain ⟨f,g,h,k,inc,inc',match0⟩ := trace_law safe_law
  refine ⟨shapes_law.1,shapes_law.2.2.1,shapes_law.2.1,shapes_law.2.2.2,f,g,h,k,inc,inc',?_⟩
  intro r a b
  obtain ⟨on0,x,y⟩ := match0 r a b
  exact ⟨on0.2,reading_law _ _ x,reading_law _ _ y,distance_law _ _ x,distance_law _ _ y⟩

theorem full_fails : ¬ PerTime (fun _ => true) := by
  intro g
  exact clean_law g 1688103492 (-173230345) (.inl ⟨rfl,rfl⟩) rfl rfl
end OldReports

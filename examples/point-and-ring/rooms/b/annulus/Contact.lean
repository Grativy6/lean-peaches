import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! A test vanishing throughout the contact annulus gives a bound on
work at any shutdown time. Input laws are the integrated radial energy
balance and the weak equation tested against that function. -/
noncomputable section
namespace RingLab.Annulus
open Real Set MeasureTheory

abbrev Field := ℝ → ℝ
abbrev Section := ℝ → Field

def entry (q : ℝ) := Real.exp (-q/2)
def band : Set ℝ := Icc ((1.95:ℝ)^2) (2.05^2)
def radiusWeight (q : ℝ) := q
def unitWeight (_ : ℝ) : ℝ := 1

def pair (w f g : Field) : ℝ :=
  ∫ q in Ioi (0:ℝ), w q * f q * g q

def finite (w f g : Field) : Prop :=
  IntegrableOn (fun q => w q * f q * g q) (Ioi (0:ℝ)) volume

def good (w f g : Field) : Prop := finite w f f ∧ finite w f g ∧ finite w g g

theorem norm_entry : pair radiusWeight entry entry = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<1+1)
    (by norm_num : (0:ℝ)<1)
  have p : (∫ q in Ioi (0:ℝ), q * exp (-q)) = 1 := by
    rw [show (1:ℝ)+1=↑(1:ℕ)+(1:ℝ) by norm_num,Gamma_nat_eq_factorial] at h
    norm_num at h
    exact h
  rw [pair,←p]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    dsimp only [entry,radiusWeight]
    rw [mul_assoc,←exp_add,show -q/2+ -q/2 = -q by ring]

theorem disjoint {force test : Field} (on_ring : ∀ q, q∉band → force q=0)
    (hole : ∀ q∈band, test q=0) : pair radiusWeight force test = 0 := by
  unfold pair
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q _
  by_cases inside : q∈band
  · rw [hole q inside,mul_zero]
  rw [on_ring q inside,mul_zero,zero_mul]

theorem square {w f g : Field} (hw : ∀ q>0, 0 ≤ w q)
    (h : good w f g) : 2*pair w f g ≤ pair w f f + pair w g g := by
  obtain ⟨ff,fg,gg⟩ := h
  unfold finite at ff fg gg
  unfold pair
  rw [←integral_const_mul,←integral_add ff gg]
  apply setIntegral_mono_on (fg.const_mul 2) (ff.add gg) measurableSet_Ioi
  intro q hq
  rw [Pi.add_apply]
  linarith only [mul_nonneg (hw q hq) (sq_nonneg (f q-g q))]

def history (T : ℝ) (x y : Section) := ∫ t in (0:ℝ)..T, pair unitWeight (x t) (y t)
def paid (T : ℝ) (f force : Section) :=
  ∫ t in (0:ℝ)..T, 2*pair radiusWeight (f t) (force t)

structure Trial (T : ℝ) (f force test X Z : Section) : Prop where
  time : 0 ≤ T
  initial : f 0 = entry
  support : ∀ t ∈ Icc 0 T, ∀ q, q ∉ band → force t q = 0
  hole : ∀ t ∈ Icc 0 T, ∀ q∈band, test t q = 0
  terminal : good radiusWeight (f T) (test T)
  slices : ∀ t ∈ Icc 0 T, good unitWeight (X t) (Z t)
  xx : IntervalIntegrable (fun t => pair unitWeight (X t) (X t)) volume 0 T
  xz : IntervalIntegrable (fun t => pair unitWeight (X t) (Z t)) volume 0 T
  zz : IntervalIntegrable (fun t => pair unitWeight (Z t) (Z t)) volume 0 T
  energy : pair radiusWeight (f T) (f T) + history T X X + paid T f force ≤
    pair radiusWeight (f 0) (f 0)
  weak : pair radiusWeight (f 0) (test 0) = pair radiusWeight (f T) (test T) +
    history T X Z + ∫ t in (0:ℝ)..T, pair radiusWeight (force t) (test t)

variable {T : ℝ} {f force test X Z : Section}

theorem cap (trial : Trial T f force test X Z) :
    paid T f force ≤ 1 - 2*pair radiusWeight entry (test 0) +
      (pair radiusWeight (test T) (test T) + history T Z Z) := by
  have free : (∫ t in (0:ℝ)..T, pair radiusWeight (force t) (test t)) = 0 := by
    have eq : (∫ t in (0:ℝ)..T, pair radiusWeight (force t) (test t)) =
        ∫ _ in (0:ℝ)..T, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le trial.time] at ht
      exact disjoint (trial.support t ht) (trial.hole t ht)
    rw [eq]; simp
  have past : 2*history T X Z ≤ history T X X + history T Z Z := by
    unfold history
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add trial.xx trial.zz]
    apply intervalIntegral.integral_mono_on trial.time (trial.xz.const_mul 2)
      (trial.xx.add trial.zz)
    intro t ht
    exact square (fun _ _ => zero_le_one) (trial.slices t ht)
  have stop := square (w:=radiusWeight) (fun q h => h.le) trial.terminal
  have old := trial.energy
  have m := trial.weak
  rw [trial.initial,norm_entry] at old
  rw [trial.initial,free] at m
  linarith only [past,stop,old,m]

#print axioms norm_entry
#print axioms cap
end RingLab.Annulus

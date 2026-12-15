import Radial

/-! Radii use the original length scale. Speeds are divided by the
reference peak at time three. Angles use the circle of one turn. -/
noncomputable section
namespace RingLab.Probe.Round
open Real Set

abbrev Field := ℝ → Circle → ℝ

def ref (r : ℝ) := r/2 * exp ((4-r^2)/8)

/-- The board vortex in units of its original maximum speed. -/
theorem reference (r : ℝ) :
    ref r * onTwo false = r * ω 1 (width 2 (1/2) 3) (r^2) := by
  rw [ref,board_speed,width,ω,show (2:ℝ)+4*(1/2)*3=8 by norm_num]
  have e : exp ((4-r^2)/8)*exp (-(1/2)) = exp (-(r^2)/8) := by
    rw [←exp_add];congr 1;ring
  rw [←e]
  ring

theorem values : ref 0=0 ∧ ref 2=1 := by norm_num [ref]

theorem ref_positive {r : ℝ} (hr : 0<r) : 0<ref r := by unfold ref;positivity

theorem ref_nonneg {r : ℝ} (hr : 0≤r) : 0≤ref r := by unfold ref;positivity

theorem ref_cont : Continuous ref := by unfold ref;fun_prop

theorem slope (x : ℝ) : deriv ref x = (4-x^2)/8 * exp ((4-x^2)/8) := by
  have v := ((hasDerivAt_id' x).div_const 2).mul
    ((((hasDerivAt_id' x).pow 2).const_sub 4).div_const 8).exp
  refine v.deriv.trans ?_
  simp only [Pi.pow_apply]
  ring

theorem rising : StrictMonoOn ref (Icc 0 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ref_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [slope]
  exact mul_pos (div_pos (by nlinarith [hx.1,hx.2]) (by norm_num)) (exp_pos _)

theorem falling : StrictAntiOn ref (Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) ref_cont.continuousOn
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  rw [slope]
  exact mul_neg_of_neg_of_pos (by nlinarith) (exp_pos _)

theorem ref_max {r : ℝ} (hr : 0≤r) : ref r≤1 := by
  rw [←values.2]
  rcases le_total r 2 with le|le
  · exact rising.monotoneOn ⟨hr,le⟩ (by simp) le
  exact falling.antitoneOn (by simp) le le

/-- A linear tent fits under the peak. This bound lets us leave
an entire measured ray unchanged, including radii beyond the peak. -/
theorem tent_le {r : ℝ} (hr : 0≤r) : 1-|r-2| ≤ ref r := by
  unfold ref
  rcases le_total r 2 with low|high
  · rw [abs_of_nonpos (by linarith : r-2≤0)]
    have good : 1≤exp ((4-r^2)/8) := Real.one_le_exp_iff.mpr (by nlinarith)
    nlinarith
  rw [abs_of_nonneg (by linarith : 0≤r-2)]
  by_cases le : r≤3
  · nlinarith [add_one_le_exp ((4-r^2)/8),exp_pos ((4-r^2)/8)]
  have := ref_nonneg hr
  unfold ref at this
  linarith

/-- There is a circle, about the supplied origin, of global maxima. -/
def Perfect (v : Field) :=
  ∃ b : ℝ, 0<b ∧ ∀ x r y, 0≤r → v r y ≤ v b x

/-- Allow a positive additive tolerance, measured in reference peak units. -/
def Close (τ : ℝ) (v : Field) :=
  ∃ b : ℝ, 0<b ∧ ∀ x r y, 0≤r → v r y < v b x + τ

def Crest (v : Field) (ρ : Circle → ℝ) :=
  Continuous ρ ∧ ∀ x, 1<ρ x ∧ ρ x<3 ∧
    StrictMonoOn (fun r ↦ v r x) (Icc 0 (ρ x)) ∧
    StrictAntiOn (fun r ↦ v r x) (Ici (ρ x))

/-- A restrictive class already sufficient for the impossibility results. -/
structure Admits (μ : ℝ) (v : Field) : Prop where
  cont : Continuous (Function.uncurry v)
  origin : ∀ x, v 0 x=0
  positive : ∀ r, 0<r → ∀ x, 0<v r x
  cap : ∀ r, 0≤r → ∀ x, v r x≤1+μ
  angular : ∀ r, 0≤r → Regular 4 (v r)
  ridge : ∃ ρ, Crest v ρ

def circle : Field := fun r _ ↦ ref r

theorem nominal {μ : ℝ} (h : 0≤μ) : Admits μ circle ∧ Perfect circle := by
  refine ⟨⟨?_,fun _ ↦ values.1,fun _ hr _ ↦ ref_positive hr,?_,?_,?_⟩,2,by norm_num,?_⟩
  · exact ref_cont.comp continuous_fst
  · exact fun _ hr _ ↦ (ref_max hr).trans (by linarith)
  · intro _ _ x y
    exact le_add_of_nonneg_right (by positivity)
  · exact ⟨fun _ ↦ 2,continuous_const,fun _ ↦ ⟨by norm_num,by norm_num,rising,falling⟩⟩
  intro _ _ _ hr
  exact (ref_max hr).trans_eq values.2.symm

#print axioms reference
#print axioms rising
#print axioms falling
#print axioms tent_le
#print axioms nominal
end RingLab.Probe.Round

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Taking a signed partial sum of the row error introduces a second
difference of the complex powers. This estimate stays finite on Re(s)=1/2. -/
noncomputable section
namespace CleanPeaches.PowerDifference
open Complex MeasureTheory Filter Set
open scoped Topology

def fall (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(-s)
def jump (s : ℂ) (x : ℝ) : ℂ := fall s x - fall s (x+1)
def second (s : ℂ) (x : ℝ) : ℂ := jump s x - jump s (x+1)
def fee (x : ℝ) : ℝ := 1 / (x*(x+1)*Real.sqrt x)

theorem away {x : ℝ} (p : 0 < x) : 0 ∉ uIcc x (x+1) := by
  rw [uIcc_of_le (by linarith)]
  exact fun h ↦ p.not_ge h.1

theorem interval {s : ℂ} (nz : s ≠ 0) {x : ℝ} (p : 0 < x) :
    jump s x = s * ∫ t in x..x+1, fall (s+1) t := by
  have ne : -(s+1) ≠ -1 := by exact fun h ↦ nz (by linear_combination -h)
  unfold jump fall
  rw [integral_cpow (Or.inr ⟨ne,away p⟩), show -(s+1)+1 = -s by ring]
  field_simp
  ring

theorem next_bound {s : ℂ} (p : 1/2 ≤ s.re) {x t : ℝ} (one : 1 ≤ x) (lo : x ≤ t) :
    ‖jump (s+1) t‖ ≤ ‖s+1‖ * fee x := by
  have xp := zero_lt_one.trans_le one
  have tp := xp.trans_le lo
  have nz : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re,one_re];linarith)
  have r : IntervalIntegrable (fun u : ℝ ↦ u^(-2:ℝ)) volume t (t+1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (away tp))
  have point (u : ℝ) (hu : u ∈ Ioc t (t+1)) :
      ‖fall (s+1+1) u‖ ≤ (Real.sqrt x)⁻¹ * u^(-2:ℝ) := by
    have up := tp.trans hu.1
    rw [fall,norm_cpow_eq_rpow_re_of_pos up,neg_re,add_re,add_re,one_re,
      show -(s.re+1+1) = -s.re + -2 by ring,Real.rpow_add up]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_neg up.le, Real.sqrt_eq_rpow]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
      ((Real.rpow_le_rpow xp.le (lo.trans hu.1.le) (by norm_num : (0:ℝ) ≤ 1/2)).trans
        (Real.rpow_le_rpow_of_exponent_le (one.trans (lo.trans hu.1.le)) p))
  rw [interval nz tp,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : t ≤ t+1)
    (.of_forall point) (r.const_mul _)).trans ?_
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,away tp⟩),
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one]
  have e : ((t+1)⁻¹ - t⁻¹)/(-1) = 1/(t*(t+1)) := by field_simp;ring
  rw [e,fee,show 1/(x*(x+1)*Real.sqrt x) = (Real.sqrt x)⁻¹ * (1/(x*(x+1))) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul lo (by linarith) (by positivity) tp.le)

theorem bound {s : ℂ} (p : 1/2 ≤ s.re) {x : ℝ} (one : 1 ≤ x) :
    ‖second s x‖ ≤ ‖s‖ * ‖s+1‖ * fee x := by
  have xp := zero_lt_one.trans_le one
  have nz := ne_zero_of_re_pos (show 0<s.re by linarith)
  have int (z : ℝ) (zp : 0 < z) :
      IntervalIntegrable (fall (s+1)) volume z (z+1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (away zp))
  have shift : IntervalIntegrable (fun t ↦ fall (s+1) (t+1)) volume x (x+1) :=
    by simpa using (int (x+1) (by positivity)).comp_add_right 1
  have lim : ‖∫ t in x..x+1, jump (s+1) t‖ ≤ ‖s+1‖ * fee x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=jump (s+1))
      (a:=x) (b:=x+1) (C:=‖s+1‖*fee x) (fun y hy ↦
        next_bound p one ((uIoc_of_le (by linarith : x ≤ x+1)) ▸ hy : y ∈ Ioc x (x+1)).1.le)
    simpa using h
  have e : second s x = s * ∫ t in x..x+1, jump (s+1) t := by
    rw [second,interval nz xp,interval nz (by positivity : 0<x+1),
      ← intervalIntegral.integral_comp_add_right (fall (s+1)) (a:=x) (b:=x+1) 1,
      ← mul_sub, ← intervalIntegral.integral_sub (int _ xp) shift]
    rfl
  rw [e,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left lim (norm_nonneg _)

theorem tends {s : ℂ} (p : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ fall s ((n:ℝ)+1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have grow : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show (n:ℝ) ≤ n+1 by simp) tendsto_natCast_atTop_atTop
  apply ((tendsto_rpow_neg_atTop p).comp grow).congr
  intro n
  rw [fall,norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < n+1),neg_re]
  rfl

end CleanPeaches.PowerDifference

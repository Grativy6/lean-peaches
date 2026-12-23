import Cleared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FunProp

noncomputable section
namespace Stripes.Phase
open MeasureTheory intervalIntegral Polynomial Window.Settling

def L : ℝ := Real.log 2
theorem L_pos : 0 < L := Real.log_pos (by norm_num : (1:ℝ)<2)
theorem L_lt : L < 1 := by
  unfold L
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)]

def taper (s : ℝ) := 2*Real.exp (-s)-1
theorem taper_zero : taper 0 = 1 := by norm_num [taper]
theorem taper_end : taper L = 0 := by
  rw [taper,L,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

theorem taper_deriv (s : ℝ) : HasDerivAt taper (-(taper s+1)) s := by
  convert ((((hasDerivAt_id' s).neg.exp).const_mul 2).sub_const 1) using 1
  · rfl
  unfold taper
  simp only [Pi.neg_apply]
  ring

def wave (z : ℂ) (s : ℝ) : ℂ := Complex.exp (z*s)
def kernel (k : ℕ) (z : ℂ) (s : ℝ) : ℂ := (taper s:ℂ)^k * wave z s
def G (k : ℕ) (z : ℂ) := ∫ s in (0:ℝ)..L, kernel k z s
def F (k : ℕ) (z : ℂ) := aeval z (cleared k)
def fall (k : ℕ) (z : ℂ) := aeval z (falling k)

theorem kernel_cont (k : ℕ) (z : ℂ) : Continuous (kernel k z) := by
  unfold kernel taper wave
  fun_prop

theorem continuous_G (k : ℕ) : Continuous (G k) := by
  apply continuous_parametric_intervalIntegral_of_continuous' (f:=kernel k)
  unfold Function.uncurry kernel wave taper
  fun_prop

theorem wave_deriv (z : ℂ) (s : ℝ) : HasDerivAt (wave z) (z*wave z s) s := by
  have h := (((hasDerivAt_id' s).ofReal_comp).const_mul z).cexp
  simpa only [wave,Complex.ofReal_one,mul_one,mul_comm z (Complex.exp _)] using! h

theorem kernel_deriv (k : ℕ) (z : ℂ) (s : ℝ) :
    HasDerivAt (kernel (k+1) z)
      ((z-(k+1))*kernel (k+1) z s-(k+1)*kernel k z s) s := by
  convert ((taper_deriv s).ofReal_comp.fun_pow (k+1)).mul (wave_deriv z s) using 1
  · rfl
  simp only [kernel,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Complex.ofReal_neg,
    Complex.ofReal_add,Complex.ofReal_one,pow_succ]
  ring

theorem G_zero (z : ℂ) : z * G 0 z = wave z L - 1 := by
  have h : Continuous (fun t => z*wave z t) := by unfold wave;fun_prop
  have e := integral_eq_sub_of_hasDerivAt (f:=wave z) (f':=fun s => z*wave z s)
    (fun s _ => wave_deriv z s) (h.intervalIntegrable 0 L)
  rw [intervalIntegral.integral_const_mul,show wave z 0=1 by simp [wave]] at e
  simpa only [G,kernel,pow_zero,one_mul] using e

theorem G_step (k : ℕ) (z : ℂ) :
    (z-(k+1))*G (k+1) z = (k+1)*G k z-1 := by
  have a : Continuous (fun s => (z-(k+1))*kernel (k+1) z s) :=
    continuous_const.mul (kernel_cont (k+1) z)
  have b : Continuous (fun s => ((k:ℂ)+1)*kernel k z s) :=
    continuous_const.mul (kernel_cont k z)
  have e := integral_eq_sub_of_hasDerivAt (f:=kernel (k+1) z)
    (f':=fun s => (z-(k+1))*kernel (k+1) z s-(k+1)*kernel k z s)
    (fun s _ => kernel_deriv k z s) ((a.sub b).intervalIntegrable 0 L)
  rw [intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    show kernel (k+1) z L=0 by simp [kernel,taper_end],
    show kernel (k+1) z 0=1 by simp [kernel,taper_zero,wave]] at e
  unfold G
  linear_combination e

theorem fall_succ (k : ℕ) (z : ℂ) : fall (k+1) z = (z-k)*fall k z := by
  simp [fall,falling]

theorem F_succ (k : ℕ) (z : ℂ) : F (k+1) z = (k+1)*F k z + fall (k+1) z := by
  simp [F,cleared,fall]

/-- This is the exact interpolation remainder on the original polynomial. -/
theorem remainder_identity (k : ℕ) (z : ℂ) :
    fall (k+1) z * G k z = k.factorial*wave z L - F k z := by
  induction k with
  | zero => simpa [fall,F,falling,cleared] using G_zero z
  | succ k ih =>
    rw [fall_succ (k+1),mul_assoc,mul_left_comm,
      Nat.cast_succ,G_step,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,F_succ]
    linear_combination ((k:ℂ)+1)*ih

end Stripes.Phase

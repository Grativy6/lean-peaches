import RemainderKernel

noncomputable section
namespace Stripes.Phase
open MeasureTheory intervalIntegral

def envelope (k : ℕ) (x s : ℝ) := taper s ^ k * Real.exp (x*s)

def slope (k : ℕ) (x s : ℝ) :=
  ((x-(k+1))*taper s - (k+1)) * taper s ^ k * Real.exp (x*s)

theorem envelope_deriv (k : ℕ) (x s : ℝ) :
    HasDerivAt (envelope (k+1) x) (slope k x s) s := by
  convert ((taper_deriv s).fun_pow (k+1)).mul (((hasDerivAt_id' s).const_mul x).exp) using 1
  · rfl
  simp only [slope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem taper_strict {a b : ℝ} (lt : a < b) : taper b < taper a := by
  have h := Real.exp_lt_exp.mpr (neg_lt_neg lt)
  unfold taper
  linarith

theorem taper_nonneg {s : ℝ} (endAt : s ≤ L) : 0 ≤ taper s := by
  rcases endAt.eq_or_lt with rfl|lt
  · exact taper_end.ge
  · exact taper_end.ge.trans (taper_strict lt).le

theorem taper_le {s : ℝ} (start : 0 ≤ s) : taper s ≤ 1 := by
  rcases start.eq_or_lt with e|lt
  · rw [←e,taper_zero]
  · exact (taper_strict lt).le.trans taper_zero.le

theorem factor_neg {k : ℕ} {x s : ℝ} (bound : x ≤ 2*(k+1)) (pos : 0 < s)
    (endAt : s ≤ L) : (x-(k+1))*taper s - (k+1) < 0 := by
  have less : taper s < 1 := (taper_strict pos).trans_eq taper_zero
  have le : x-(k+1) ≤ (k:ℝ)+1 := by linarith
  exact sub_neg.mpr ((mul_le_mul_of_nonneg_right le (taper_nonneg endAt)).trans_lt
    (by nlinarith [mul_pos (by positivity : 0 < (k:ℝ)+1) (sub_pos.mpr less)]))

def antideriv (y s : ℝ) := (1-Real.cos (y*s))/y

theorem sine_deriv {y : ℝ} (pos : 0 < y) (s : ℝ) :
    HasDerivAt (antideriv y) (Real.sin (y*s)) s := by
  convert (((((hasDerivAt_id' s).const_mul y).cos).const_sub 1).div_const y) using 1
  · rfl
  simp [pos.ne']

theorem transformed_pos (k : ℕ) {x y : ℝ} (bound : x ≤ 2*(k+1)) (pos : 0 < y) :
    0 < ∫ s in (0:ℝ)..L, -(slope k x s * antideriv y s) := by
  apply intervalIntegral.integral_pos L_pos
  · unfold slope taper antideriv
    fun_prop
  · intro s hs
    have neg : slope k x s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (factor_neg bound hs.1 hs.2).le
          (pow_nonneg (taper_nonneg hs.2) _)) (Real.exp_pos _).le
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg neg
      (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) pos.le))
  · let s := min (L/2) (Real.pi/y)
    have hs : 0 < s := lt_min (half_pos L_pos) (div_pos Real.pi_pos pos)
    have small : s < L := (min_le_left _ _).trans_lt (half_lt_self L_pos)
    have within : y*s ≤ Real.pi := by
      rw [mul_comm,← le_div_iff₀ pos]
      exact min_le_right _ _
    have hn : 0 < taper s := taper_end.ge.trans_lt (taper_strict small)
    have neg : slope k x s < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (factor_neg bound hs small.le)
        (pow_pos hn _)) (Real.exp_pos _)
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl within (mul_pos pos hs)
    rw [Real.cos_zero] at hcos
    exact ⟨s,⟨hs.le,small.le⟩,neg_pos.mpr
      (mul_neg_of_neg_of_pos neg (div_pos (sub_pos.mpr hcos) pos))⟩

theorem sine_pos (k : ℕ) {x y : ℝ} (bound : x ≤ 2*(k+1)) (pos : 0 < y) :
    0 < ∫ s in (0:ℝ)..L, envelope (k+1) x s * Real.sin (y*s) := by
  have cont : Continuous (slope k x) := by unfold slope taper;fun_prop
  have sin : Continuous (fun s => Real.sin (y*s)) := by fun_prop
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=envelope (k+1) x) (v:=antideriv y)
    (fun s _ => envelope_deriv k x s) (fun s _ => sine_deriv pos s)
    (cont.intervalIntegrable 0 L) (sin.intervalIntegrable 0 L)
  rw [eq,show envelope (k+1) x L = 0 by simp [envelope,taper_end],
    show antideriv y 0 = 0 by simp [antideriv],zero_mul,mul_zero,sub_zero,
    zero_sub,← intervalIntegral.integral_neg]
  exact transformed_pos k bound pos

/-- This positivity is uniform in the oscillation frequency. -/
theorem upper_G {k : ℕ} (hk : 0 < k) {z : ℂ} (bound : z.re ≤ 2*k) (pos : 0 < z.im) :
    0 < (G k z).im := by
  cases k with
  | zero => omega
  | succ k =>
    rw [G,← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm ((kernel_cont _ _).intervalIntegrable 0 L)]
    rw [Nat.cast_succ] at bound
    simpa only [Complex.imCLM_apply,kernel,←Complex.ofReal_pow,Complex.im_ofReal_mul,
      wave,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_mul,sub_zero,zero_add,add_zero,envelope,mul_assoc] using (sine_pos k bound pos)

end Stripes.Phase

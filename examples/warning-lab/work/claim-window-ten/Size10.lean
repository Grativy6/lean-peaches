import Mass10
noncomputable section
open Polynomial Finset
namespace Ten

theorem log_word (g : J → Poly) (a : V) (z : ℂ) (hz : f z=0) (nz : ∀ j, 0 < ‖see z (g j)‖) :
    Real.logb 2 ‖see z (word g a)‖ = ∑ j,(a j:ℝ)*Real.logb 2 ‖see z (g j)‖ := by
  rw [word_at z hz,norm_prod,Real.logb_prod]
  · simp [norm_pow,Real.logb_pow]
  · intro j _
    rw [norm_pow]
    exact pow_ne_zero _ (nz j).ne'

private theorem near (x y : ℝ) (xp : 0<x) (yp : 0<y)
    (h : ⌊Real.logb 2 x⌋ = ⌊Real.logb 2 y⌋) : x ≤ 2*y := by
  have a := Int.lt_floor_add_one (Real.logb 2 x)
  rw [h] at a
  apply le_of_lt
  apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) xp (by positivity : 0<2*y)).mp
  rw [Real.logb_mul (by norm_num) yp.ne']
  have e : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [e]
  linarith [Int.floor_le (Real.logb 2 y)]

private theorem triangle (z : ℂ) (U V : Poly) (m : ℕ) (le : m≤10)
    (h : ‖see z U‖ ≤ 16*‖see z V‖) :
    ‖see z (U+scale (m:ℤ) V)‖ ≤ 26*‖see z V‖ := by
  rw [see_add,see_scale]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  simp only [Int.cast_natCast,Complex.norm_natCast]
  have r : (m:ℝ)≤10 := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_right r (norm_nonneg (see z V))]

theorem arch_estimate (U V : Poly) (a b c r t : ℂ) (h : Split (pairList a b c r t))
    (d : ℕ) (hu : N U = 2^d) (hv : N V = 2^d)
    (cut : ⌊Real.logb 2 ‖see a U‖⌋ = ⌊Real.logb 2 ‖see a V‖⌋)
    (cut' : ⌊Real.logb 2 ‖see b U‖⌋ = ⌊Real.logb 2 ‖see b V‖⌋)
    (cut'' : ⌊Real.logb 2 ‖see c U‖⌋ = ⌊Real.logb 2 ‖see c V‖⌋)
    (cut3 : ⌊Real.logb 2 ‖see r U‖⌋ = ⌊Real.logb 2 ‖see r V‖⌋)
    (m : ℕ) (hm : m≤10) :
    |(N (U+scale (m:ℤ) V):ℝ)| ≤ 141167095653376*2^d := by
  have pu := pos_norm U ⟨d,hu⟩ a b c r t h
  have pv := pos_norm V ⟨d,hv⟩ a b c r t h
  have e : ‖see a U‖*‖see b U‖*‖see c U‖*‖see r U‖*‖see t U‖ = ‖see a V‖*‖see b V‖*‖see c V‖*‖see r V‖*‖see t V‖ := by
    apply le_antisymm
    · rw [← sq_le_sq₀ (by positivity) (by positivity),← arch_norm U _ _ _ _ _ h,← arch_norm V _ _ _ _ _ h,hu,hv]
    · rw [← sq_le_sq₀ (by positivity) (by positivity),← arch_norm U _ _ _ _ _ h,← arch_norm V _ _ _ _ _ h,hu,hv]
  have x : ‖see a U‖ ≤ 16*‖see a V‖ := by linarith [near _ _ pu.1 pv.1 cut, pv.1]
  have y : ‖see b U‖ ≤ 16*‖see b V‖ := by linarith [near _ _ pu.2.1 pv.2.1 cut',pv.2.1]
  have z : ‖see c U‖ ≤ 16*‖see c V‖ := by linarith [near _ _ pu.2.2.1 pv.2.2.1 cut'',pv.2.2.1]
  have z' : ‖see r U‖ ≤ 16*‖see r V‖ := by
    linarith [near _ _ pu.2.2.2.1 pv.2.2.2.1 cut3,pv.2.2.2.1]
  have xt : ‖see t U‖ ≤ 16*‖see t V‖ := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos pu.1 pu.2.1) pu.2.2.1) pu.2.2.2.1)
    rw [e]
    have w := mul_le_mul (near _ _ pv.1 pu.1 cut.symm) (near _ _ pv.2.1 pu.2.1 cut'.symm)
      pv.2.1.le (by positivity)
    have ww := mul_le_mul w (near _ _ pv.2.2.1 pu.2.2.1 cut''.symm) pv.2.2.1.le (by positivity)
    have www := mul_le_mul ww (near _ _ pv.2.2.2.1 pu.2.2.2.1 cut3.symm) pv.2.2.2.1.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right www pv.2.2.2.2.le]
  rw [arch_norm _ _ _ _ _ _ h]
  calc
    _ ≤ ((26*‖see a V‖)*(26*‖see b V‖)*(26*‖see c V‖)*(26*‖see r V‖)*(26*‖see t V‖))^2 := by
      gcongr
      · exact triangle a U V m hm x
      · exact triangle b U V m hm y
      · exact triangle c U V m hm z
      · exact triangle r U V m hm z'
      · exact triangle t U V m hm xt
    _ = 141167095653376 * (‖see a V‖*‖see b V‖*‖see c V‖*‖see r V‖*‖see t V‖)^2 := by ring
    _ = _ := by rw [← arch_norm V a b c r t h,hv];push_cast;rw [abs_of_pos (by positivity)]

end Ten

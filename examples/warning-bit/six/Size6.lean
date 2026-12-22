import Congruence6
noncomputable section
open Polynomial Finset
namespace Six

def Pure (P : Poly) := ∃ d : ℕ, N P = (2:ℤ)^d

theorem irr2 : Irreducible (2 : D) := by
  simpa using (PadicInt.irreducible_p (p:=2))

theorem val_norm (r : I → D) (hr : Split r) (U : Poly) (h : Pure U)
    (x : I → Dˣ) (s : I → ℕ) (hx : ∀ i, aeval (r i) U = (x i:D)*2^(s i)) :
    N U = (2:ℤ)^(∑ i,s i) := by
  obtain ⟨d,hd⟩ := h
  have a := prod_at r hr U
  rw [hd] at a
  push_cast at a
  simp only [hx,prod_mul_distrib,prod_pow_eq_pow_sum] at a
  have ua : ((1:Dˣ):D)*2^d = ((∏ i, x i : Dˣ):D)*2^(∑ i,s i) := by
    rw [Units.val_one,one_mul,a]
    rfl
  exact hd.trans (congrArg (fun n : ℕ => (2:ℤ)^n)
    (IsDiscreteValuationRing.unit_mul_pow_congr_pow irr2 irr2 _ _ _ _ ua))

theorem pure_word (g : J → Poly) (hg : ∀ j, Pure (g j)) (a : V) :
    Pure (word g a) := by
  obtain ⟨z,w,t,h⟩ := complex_split
  choose d hd using hg
  refine ⟨∑ j, d j * a j, ?_⟩
  apply (Int.cast_injective (α:=ℂ))
  rw [prod_at _ h]
  simp only [word_at,Int.cast_pow,Int.cast_ofNat]
  rw [prod_comm,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [prod_pow,← prod_at _ h,hd,pow_mul]
  push_cast
  rfl

theorem pos_norm (U : Poly) (hu : Pure U) (a b c : ℂ) (h : Split (pairList a b c)) :
    0 < ‖aeval a U‖ ∧ 0 < ‖aeval b U‖ ∧ 0 < ‖aeval c U‖ := by
  obtain ⟨n,e⟩ := hu
  have z := arch_norm U a b c h
  rw [e] at z
  have ne : (‖aeval a U‖*‖aeval b U‖*‖aeval c U‖)^2 ≠ 0 := by rw [← z]; positivity
  have f : ‖aeval a U‖*‖aeval b U‖*‖aeval c U‖ ≠ 0 := fun e => ne (by rw [e];norm_num)
  obtain ⟨ab,hc⟩ := mul_ne_zero_iff.mp f
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ab
  exact ⟨lt_of_le_of_ne' (norm_nonneg _) ha, lt_of_le_of_ne' (norm_nonneg _) hb,
    lt_of_le_of_ne' (norm_nonneg _) hc⟩

theorem log_word (g : J → Poly) (a : V) (z : ℂ) (nz : ∀ j, 0 < ‖aeval z (g j)‖) :
    Real.logb 2 ‖aeval z (word g a)‖ = ∑ j,(a j:ℝ)*Real.logb 2 ‖aeval z (g j)‖ := by
  rw [word_at,norm_prod,Real.logb_prod]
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

private theorem triangle (z : ℂ) (U V : Poly) (m : ℕ) (le : m≤6)
    (h : ‖aeval z U‖ ≤ 4*‖aeval z V‖) :
    ‖aeval z (U+C (m:ℤ)*V)‖ ≤ 10*‖aeval z V‖ := by
  rw [map_add,map_mul,aeval_C]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast,Complex.norm_natCast]
  have r : (m:ℝ)≤6 := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_right r (norm_nonneg (aeval z V))]

theorem arch_estimate (U V : Poly) (a b c : ℂ) (h : Split (pairList a b c))
    (d : ℕ) (hu : N U = 2^d) (hv : N V = 2^d)
    (cut : ⌊Real.logb 2 ‖aeval a U‖⌋ = ⌊Real.logb 2 ‖aeval a V‖⌋)
    (cut' : ⌊Real.logb 2 ‖aeval b U‖⌋ = ⌊Real.logb 2 ‖aeval b V‖⌋)
    (m : ℕ) (hm : m≤6) :
    |(N (U+C (m:ℤ)*V):ℝ)| ≤ 1000000*2^d := by
  have pu := pos_norm U ⟨d,hu⟩ a b c h
  have pv := pos_norm V ⟨d,hv⟩ a b c h
  have e : ‖aeval a U‖*‖aeval b U‖*‖aeval c U‖ = ‖aeval a V‖*‖aeval b V‖*‖aeval c V‖ := by
    apply le_antisymm
    · rw [← sq_le_sq₀ (by positivity) (by positivity),← arch_norm U _ _ _ h,← arch_norm V _ _ _ h,hu,hv]
    · rw [← sq_le_sq₀ (by positivity) (by positivity),← arch_norm U _ _ _ h,← arch_norm V _ _ _ h,hu,hv]
  have x : ‖aeval a U‖ ≤ 4*‖aeval a V‖ := by linarith [near _ _ pu.1 pv.1 cut, pv.1]
  have y : ‖aeval b U‖ ≤ 4*‖aeval b V‖ := by linarith [near _ _ pu.2.1 pv.2.1 cut',pv.2.1]
  have z : ‖aeval c U‖ ≤ 4*‖aeval c V‖ := by
    apply le_of_mul_le_mul_left _ (mul_pos pu.1 pu.2.1)
    rw [e]
    have w := mul_le_mul (near _ _ pv.1 pu.1 cut.symm) (near _ _ pv.2.1 pu.2.1 cut'.symm)
      pv.2.1.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right w pv.2.2.le]
  rw [arch_norm _ _ _ _ h]
  calc
    _ ≤ ((10*‖aeval a V‖)*(10*‖aeval b V‖)*(10*‖aeval c V‖))^2 := by
      gcongr
      · exact triangle a U V m hm x
      · exact triangle b U V m hm y
      · exact triangle c U V m hm z
    _ = 1000000 * (‖aeval a V‖*‖aeval b V‖*‖aeval c V‖)^2 := by ring
    _ = _ := by rw [← arch_norm V a b c h,hv];push_cast;rw [abs_of_pos (by positivity)]

end Six

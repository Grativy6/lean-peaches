import Congruence
noncomputable section
open Polynomial Finset
namespace Four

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
  obtain ⟨z,w,h⟩ := complex_split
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

theorem pos_norm (U : Poly) (hu : Pure U) (a b : ℂ) (h : Split (pairList a b)) :
    0 < ‖aeval a U‖ ∧ 0 < ‖aeval b U‖ := by
  obtain ⟨n,e⟩ := hu
  have z := arch_norm U a b h
  rw [e] at z
  have ne : (‖aeval a U‖*‖aeval b U‖)^2 ≠ 0 := by rw [← z]; positivity
  have f : ‖aeval a U‖*‖aeval b U‖ ≠ 0 := fun e => ne (by rw [e];norm_num)
  have q := mul_ne_zero_iff.mp f
  exact ⟨lt_of_le_of_ne' (norm_nonneg _) q.1, lt_of_le_of_ne' (norm_nonneg _) q.2⟩

theorem log_word (g : J → Poly) (hg : ∀ j, Pure (g j)) (a : V) (z w : ℂ)
    (h : Split (pairList z w)) :
    Real.logb 2 ‖aeval z (word g a)‖ = ∑ j,(a j:ℝ)*Real.logb 2 ‖aeval z (g j)‖ := by
  rw [word_at,norm_prod,Real.logb_prod]
  · simp [norm_pow,Real.logb_pow]
  · intro j _
    rw [norm_pow]
    exact pow_ne_zero _ (pos_norm _ (hg j) z w h).1.ne'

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

private theorem triangle (z : ℂ) (U V : Poly) (m : ℕ) (le : m≤4)
    (h : ‖aeval z U‖ ≤ 2*‖aeval z V‖) :
    ‖aeval z (U+C (m:ℤ)*V)‖ ≤ 6*‖aeval z V‖ := by
  rw [map_add,map_mul,aeval_C]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast,Complex.norm_natCast]
  have r : (m:ℝ)≤4 := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_right r (norm_nonneg (aeval z V))]

theorem arch_estimate (U V : Poly) (a b : ℂ) (h : Split (pairList a b))
    (d : ℕ) (hu : N U = 2^d) (hv : N V = 2^d)
    (cut : ⌊Real.logb 2 ‖aeval a U‖⌋ = ⌊Real.logb 2 ‖aeval a V‖⌋)
    (m : ℕ) (hm : m≤4) :
    |(N (U+C (m:ℤ)*V):ℝ)| ≤ 1296*2^d := by
  have pu := pos_norm U ⟨d,hu⟩ a b h
  have pv := pos_norm V ⟨d,hv⟩ a b h
  have e : ‖aeval a U‖*‖aeval b U‖ = ‖aeval a V‖*‖aeval b V‖ := by
    apply le_antisymm
    · rw [← sq_le_sq₀ (by positivity) (by positivity),← arch_norm U _ _ h,← arch_norm V _ _ h,hu,hv]
    · rw [← sq_le_sq₀ (by positivity) (by positivity),← arch_norm U _ _ h,← arch_norm V _ _ h,hu,hv]
  have x := near _ _ pu.1 pv.1 cut
  have y : ‖aeval b U‖ ≤ 2*‖aeval b V‖ := by
    apply le_of_mul_le_mul_left _ pu.1
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right (near _ _ pv.1 pu.1 cut.symm) pv.2.le]
  rw [arch_norm _ _ _ h]
  calc
    _ ≤ ((6*‖aeval a V‖)*(6*‖aeval b V‖))^2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (triangle a U V m hm x) (triangle b U V m hm y) (by positivity) (by positivity)) _
    _ = 1296 * (‖aeval a V‖*‖aeval b V‖)^2 := by ring
    _ = _ := by rw [← arch_norm V a b h,hv];push_cast;rw [abs_of_pos (by positivity)]

end Four

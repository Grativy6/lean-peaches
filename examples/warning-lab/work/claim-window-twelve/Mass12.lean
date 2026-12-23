import Congruence12
noncomputable section
open Polynomial Finset
namespace Twelve

def Pure (P : Poly) := ∃ d : ℕ, N P = (2:ℤ)^d

theorem irr2 : Irreducible (2 : D) := by
  simpa using (PadicInt.irreducible_p (p:=2))

theorem val_norm (r : I → D) (hr : Split r) (U : Poly) (h : Pure U)
    (x : I → Dˣ) (s : I → ℕ) (hx : ∀ i, see (r i) U = (x i:D)*2^(s i)) :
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
  obtain ⟨z,w,t,j,r,u,h⟩ := complex_split
  choose d hd using hg
  refine ⟨∑ j, d j * a j, ?_⟩
  apply (Int.cast_injective (α:=ℂ))
  rw [prod_at _ h]
  simp only [fun i => word_at _ (root_at _ h i) g a,Int.cast_pow,Int.cast_ofNat]
  rw [prod_comm,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [prod_pow,← prod_at _ h,hd,pow_mul]
  push_cast
  rfl

open scoped ComplexConjugate
theorem conj_see (g : Poly) (z : ℂ) : see (conj z) g = conj (see z g) := by
  apply mul_left_cancel₀ (show (135:ℂ) ≠ 0 by norm_num)
  rw [unscale,← show conj (135:ℂ)=135 by norm_num [map_ofNat],←map_mul,unscale]
  simp [E.ev]

theorem arch_id (g : Poly) (a b c r t q : ℂ) (h : Split (pairList a b c r t q)) :
    (N g:ℝ) = (‖see a g‖*‖see b g‖*‖see c g‖*‖see r g‖*‖see t g‖*‖see q g‖)^2 := by
  have nn := prod_at _ h g
  rw [prod_twelve] at nn
  change (N g:ℂ) = see a g * see (conj a) g * see b g * see (conj b) g * see c g * see (conj c) g * see r g * see (conj r) g * see t g * see (conj t) g * see q g * see (conj q) g at nn
  simp only [conj_see] at nn
  rw [mul_assoc _ (see b g) _,mul_assoc _ (see c g) _,mul_assoc _ (see r g) _,mul_assoc _ (see t g) _,mul_assoc _ (see q g) _] at nn
  simp only [Complex.mul_conj] at nn
  have eq : (N g : ℝ) = Complex.normSq (see a g) * Complex.normSq (see b g) * Complex.normSq (see c g) * Complex.normSq (see r g) * Complex.normSq (see t g) * Complex.normSq (see q g) := by exact_mod_cast nn
  rw [eq]
  simp only [Complex.normSq_eq_norm_sq]
  ring

theorem arch_norm (g : Poly) (a b c r t q : ℂ) (h : Split (pairList a b c r t q)) :
    |(N g:ℝ)| = (‖see a g‖*‖see b g‖*‖see c g‖*‖see r g‖*‖see t g‖*‖see q g‖)^2 := by
  rw [arch_id _ _ _ _ _ _ _ h, abs_of_nonneg (sq_nonneg _)]

theorem norm_nonneg_int (g : Poly) : 0 ≤ N g := by
  obtain ⟨a,b,c,r,t,q,h⟩ := complex_split
  exact_mod_cast (show (0:ℝ) ≤ N g by rw [arch_id _ _ _ _ _ _ _ h]; positivity)

theorem pos_norm (U : Poly) (hu : Pure U) (a b c r t q : ℂ) (h : Split (pairList a b c r t q)) :
    0 < ‖see a U‖ ∧ 0 < ‖see b U‖ ∧ 0 < ‖see c U‖ ∧ 0 < ‖see r U‖ ∧ 0 < ‖see t U‖ ∧ 0 < ‖see q U‖ := by
  obtain ⟨n,e⟩ := hu
  have z := arch_norm U a b c r t q h
  rw [e] at z
  have ne : (‖see a U‖*‖see b U‖*‖see c U‖*‖see r U‖*‖see t U‖*‖see q U‖)^2 ≠ 0 := by rw [← z]; positivity
  have u : ‖see a U‖*‖see b U‖*‖see c U‖*‖see r U‖*‖see t U‖*‖see q U‖ ≠ 0 :=
    fun eq => ne (by rw [eq];norm_num)
  obtain ⟨abcrt,hq⟩ := mul_ne_zero_iff.mp u
  obtain ⟨abcr,ht⟩ := mul_ne_zero_iff.mp abcrt
  obtain ⟨abc,hr⟩ := mul_ne_zero_iff.mp abcr
  obtain ⟨ab,hc⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ab
  exact ⟨lt_of_le_of_ne' (norm_nonneg _) ha,lt_of_le_of_ne' (norm_nonneg _) hb,
    lt_of_le_of_ne' (norm_nonneg _) hc,lt_of_le_of_ne' (norm_nonneg _) hr,
    lt_of_le_of_ne' (norm_nonneg _) ht,lt_of_le_of_ne' (norm_nonneg _) hq⟩

end Twelve

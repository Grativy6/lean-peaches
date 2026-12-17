import New.Reduction.PrimeSums
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.Data.Nat.ModEq
import Mathlib.Tactic

/-! Can the threshold for absolute errors ignore the auxiliary prime?
The class is the one used in the actual prime remainder. No zero-free
criterion, endpoint, or lifted family is an input. -/
namespace Quiet24
open New ZMod Finset Real Filter
noncomputable section
set_option maxRecDepth 4096

variable {q : ℕ} [NeZero q]

/-- The progression used in the criterion is a reduced class. -/
theorem reduced {Q : ℕ} (pos : 0 < Q) (four : 4 ∣ Q) :
    (Q/2-1).Coprime Q := by
  have h₂ : (Q/2-1).Coprime 2 := Nat.coprime_two_right.mpr ⟨Q/4 - 1, by omega⟩
  have h₁ : (Q/2-1).Coprime (Q/2-1+1) := by simp
  have result := h₂.mul_right h₁
  rwa [show 2*(Q/2-1+1) = Q by omega] at result

/-- Multiply q by an odd number W. A prime in the enlarged box stays
in the required original box, and W divides d+1. -/
theorem prime (hq : 18480 ∣ q) {W : ℕ} (odd : Odd W) (X : ℕ) :
    ∃ P : Parameters, P.q₀ = q ∧ X < P.d ∧ W ∣ P.d+1 := by
  have pos := NeZero.pos q
  have w : 0 < W := by obtain ⟨_,e⟩ := odd; omega
  have big := Nat.mul_pos pos w
  have four : 4 ∣ q*W := (show 4 ∣ 18480 by decide).trans (hq.trans (dvd_mul_right q W))
  obtain ⟨d,hd,p,c⟩ := Nat.forall_exists_prime_gt_and_modEq X big.ne' (reduced big four)
  obtain ⟨twice,once⟩ := (Nat.modEq_div_two_sub_one_iff
    (even_iff_two_dvd.mpr ((show 2 ∣ 4 by decide).trans four)) big.ne').mp c
  have cop : W.Coprime 2 := Nat.coprime_two_right.mpr odd
  have small : ¬ q ∣ d+1 := by
    rintro ⟨k,hk⟩
    rw [hk, mul_left_comm] at twice
    exact once (hk ▸ mul_dvd_mul_left q (cop.dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left pos twice)))
  let P : Parameters :=
    { q₀ := q, d := d, dvd_q₀ := hq, d_prime := p
      q₀_dvd_and_not_dvd := ⟨(dvd_mul_right q W).trans twice,small⟩ }
  exact ⟨P,rfl,hd,cop.dvd_of_dvd_mul_left ((dvd_mul_left W q).trans twice)⟩

theorem sign {d n : ℕ} [hd : Fact d.Prime] (big : 2 < d) (four : n % 4 = 1)
    (yes : n ∣ d+1) : chiK d n = 1 := by
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  have minus : (-1:ℤ) ≡ d [ZMOD n] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact_mod_cast yes
  rw [chiK_eq_legendreSym,jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four four (hd.out.odd_of_ne_two big.ne'),
    jacobiSym.mod_left' minus.symm,jacobiSym.at_neg_one odd,χ₄_nat_one_mod_four four]

/-- Zero *actual* coefficients through an arbitrary cutoff. The parameter
d is selected after N. The construction can also exceed any size X. -/
theorem silent (hq : 18480 ∣ q) (N X : ℕ) :
    ∃ P : Parameters, P.q₀ = q ∧ X < P.d ∧
      ∀ n ≤ N, lambdaKResidueClass P.d q n = 0 := by
  classical
  let S := (range (N+1)).filter Odd
  have odd : Odd (∏ n ∈ S, n) :=
    prod_induction id Odd (fun _ _ ↦ Odd.mul) (by norm_num) (fun n hn ↦ (mem_filter.mp hn).2)
  obtain ⟨P,h,d,all⟩ := prime hq odd X
  refine ⟨P,h,d,?_⟩
  intro n hn
  rw [lambdaKResidueClass_eq_ite]
  split
  · rename_i cls
    have a : n ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff n 1 q).mp (by simpa using cls)
    have four : n % 4 = 1 := a.of_dvd ((show 4 ∣ 18480 by decide).trans hq)
    have mem : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.odd_iff.mpr (by omega)⟩
    have hit : n ∣ P.d+1 := (dvd_prod_of_mem id mem).trans all
    have g : 2 < P.d := lt_trans (by decide) P.sixty_four_lt_d
    simp [lambdaKResidueClass,sign g four hit]
  · rfl

end
end Quiet24

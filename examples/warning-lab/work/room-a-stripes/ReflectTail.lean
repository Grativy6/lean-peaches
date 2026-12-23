import ComplementCost
import GapBorrow

noncomputable section
namespace Stripes.Reflection
open Polynomial Density Center Finset

variable {a k j : ℕ}

/-- Each omitted term past a has order at least a+1. The denominator
    costs at most the logarithm of the distance, even for a huge k. -/
theorem past_address (lt : a < j) (le : j ≤ k) :
    High ((w k j:ℚ)/((a:ℚ)-j)) ((a:ℤ)+1) := by
  have diff : 0 < j-a := by omega
  have ord : Exact ((a:ℚ)-j) ((j-a).factorization 2:ℤ) := by
    have cast : (a:ℚ)-j= -((j-a:ℕ):ℚ) := by rw [Nat.cast_sub lt.le];ring
    rw [cast]
    exact ⟨neg_ne_zero.mpr (by exact_mod_cast diff.ne'),
      by rw [padicValRat.neg,nat_cost]⟩
  have upper := Nat.le_log_of_pow_le (by decide : 1<2) (Nat.ordProj_le 2 diff.ne')
  have strict := Nat.log_lt_self 2 diff.ne'
  exact ((weight le).div ord).high.of_le (by omega)

theorem remove_late (le : a ≤ k) :
    High (moment a k 1 - ∑ j ∈ range a, (w k j:ℚ)/((a:ℚ)-j)) ((a:ℤ)+1) := by
  have sub : range a ⊆ (range (k+1)).erase a := by
    intro i mem
    have := mem_range.mp mem
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  simp only [moment,pow_one,← sum_sdiff_eq_sub sub]
  apply High.sum
  intro j h
  obtain ⟨inset,out⟩ := mem_sdiff.mp h
  obtain ⟨diff,lo⟩ := mem_erase.mp inset
  exact past_address (by rw [mem_range] at out;omega) (mem_range_succ_iff.mp lo)

/-- Evaluate the finite polynomial used in the complement proof.
    The two factorials are the only clearing factors. -/
theorem regular_value (a k : ℕ) :
    (((regular a).eval (k:ℤ):ℤ):ℚ) =
      ((a.factorial:ℚ)*(a+1).factorial)*
        ∑ j ∈ range (a+1), (w k j:ℚ)/(((a+1:ℕ):ℚ)-j) := by
  rw [regular,Mirror.regular_at _ _ _ _ le_rfl,Int.cast_mul,Int.cast_natCast,
    ← scaled _ _ _ (Nat.lt_succ_self a),base_sample]
  push_cast
  ring

theorem unit_cost (a : ℕ) :
    Exact ((a.factorial:ℚ)*(a+1).factorial) (multiplier a) := by
  have price (j : ℕ) : Exact (j.factorial:ℚ) (vf j) :=
    ⟨by exact_mod_cast Nat.factorial_ne_zero _,nat_cost _⟩
  rw [multiplier,Nat.cast_add]
  exact (price a).mul (price _)

end Stripes.Reflection

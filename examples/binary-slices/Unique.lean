import Interior
import First

/-! At the first loss of dominance in the additive model there is a
single set of weights, up to scaling and naming. -/
namespace BinarySlices
open Finset

variable {V : Type} {w : V → ℝ} {d : ℝ} {S : Finset V}

theorem small_minimum (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (sep : apart w S d) (cap : mass w S ≤ ((2:ℝ)^S.card+1)*d)
    (light : ∃ i ∈ S, w i < 2*d) : dominates w S d := by
  classical
  obtain ⟨i,hi,small⟩ := light
  obtain ⟨x,hx,low⟩ := exists_min_image S w ⟨i,hi⟩
  exact small_first non pos sep (by linarith) hx low ((low i hi).trans_lt small)

noncomputable def exampleWeight (d : ℝ) (i : ℕ) := edge i * d

theorem scale (A : Finset ℕ) :
    mass (exampleWeight d) A = mass edge A * d := by
  simp only [exampleWeight,mass,sum_mul]

theorem scaled (n : ℕ) (lo : 2 ≤ n) (pos : 0 < d) :
    mass (exampleWeight d) (range n) = ((2:ℝ)^n+1)*d ∧
      apart (exampleWeight d) (range n) d := by
  obtain ⟨sum,sep⟩ := edge_works n lo
  refine ⟨by rw [scale,sum],?_⟩
  intro A ha B hb e
  rw [scale,scale]
  rcases sep A ha B hb e with h|h
  · left;simpa [add_mul] using mul_le_mul_of_nonneg_right h pos.le
  right;simpa [add_mul] using mul_le_mul_of_nonneg_right h pos.le

/-- Even a weak failure at or below the threshold forces *all* the
weights. The equality here forgets visit names, not repeated values.
Separation implies the weights are all different. -/
theorem only_exception (lo : 3 ≤ S.card) (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (sep : apart w S d) (cap : mass w S ≤ ((2:ℝ)^S.card+1)*d)
    (breaks : ¬dominates w S d) :
    mass w S = ((2:ℝ)^S.card+1)*d ∧
      S.image w = (range S.card).image (exampleWeight d) := by
  have floor (i : V) (hi : i ∈ S) : 2*d ≤ w i :=
    le_of_not_gt fun h => breaks (small_minimum non pos sep cap ⟨i,hi,h⟩)
  have eq := le_antisymm cap (le_of_not_gt fun h => breaks (near S non pos sep h))
  obtain ⟨total,disjoint⟩ := scaled S.card (by omega) pos
  refine ⟨eq,compare_full pos sep floor eq disjoint ?_ ?_ (card_range _).symm⟩
  · exact fun i _ => mul_le_mul_of_nonneg_right (min_two i) pos.le
  rwa [card_range]

theorem attained_exception (n : ℕ) (lo : 3 ≤ n) (pos : 0 < d) :
    mass (exampleWeight d) (range n) = ((2:ℝ)^n+1)*d ∧
    apart (exampleWeight d) (range n) d ∧ ¬dominates (exampleWeight d) (range n) d := by
  obtain ⟨sum,sep⟩ := scaled n (by omega) pos
  obtain ⟨_,_,two,fail⟩ := sharp n lo
  refine ⟨sum,sep,?_⟩
  intro dom
  have compare := dom 2 two
  have eq : smaller (exampleWeight d) (range n) 2 = smaller edge (range n) 2 := by
    ext i
    simp [smaller,exampleWeight,mul_lt_mul_iff_of_pos_right pos]
  rw [eq,scale,exampleWeight] at compare
  linarith [mul_lt_mul_of_pos_right fail pos]

#print axioms only_exception
#print axioms attained_exception
end BinarySlices

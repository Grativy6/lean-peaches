import LastWeight

/-! Count possible erasures by embedding the readings into the same
finite interval of integer points. -/
namespace BinarySlices
open Finset

variable {V : Type} {w : V → ℝ} {S : Finset V} {b : ℕ}

def integerWeights (w : V → ℝ) := ∀ i, ∃ m : ℕ, w i = m

noncomputable def grid (b : ℕ) :=
  (range (b+1)).image fun i : ℕ => (i:ℝ)

theorem grid_card (b : ℕ) : (grid b).card = b+1 := by
  unfold grid
  rw [card_image_of_injective _ Nat.cast_injective,card_range]

theorem sum_integer (int : integerWeights w) (s : Finset V) : ∃ m : ℕ, mass w s = m := by
  choose f h using int
  exact ⟨∑ i ∈ s, f i, by simp only [mass,h,Nat.cast_sum]⟩

theorem subset_grid (int : integerWeights w) (cap : mass w S ≤ b) : spectrum w S ⊆ grid b := by
  intro a mem
  obtain ⟨T,le,rfl⟩ := attained.mp mem
  obtain ⟨m,h⟩ := sum_integer int T
  have non (i) : 0 ≤ w i := by
    obtain ⟨j,hj⟩ := int i
    rw [hj]
    exact Nat.cast_nonneg j
  have small : mass w T ≤ mass w S := sum_le_sum_of_subset_of_nonneg le (fun i _ _ => non i)
  have hi : m ≤ b := by exact_mod_cast h.ge.trans (small.trans cap)
  exact mem_image.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hi),h.symm⟩

theorem edge_int : integerWeights edge := by
  intro i
  by_cases z : i = 0
  · exact ⟨2,by simp [edge,z]⟩
  by_cases o : i = 1
  · exact ⟨3,by simp [edge,o]⟩
  exact ⟨2^i,by simp [edge,z,o]⟩

theorem normal_int : integerWeights (fun i : ℕ => (2:ℝ)^i) :=
  fun i => ⟨2^i,by simp⟩

theorem bump_int (n k : ℕ) : integerWeights (bumped n k) := by
  intro i
  refine ⟨2^i+(if i=n then k else 0),?_⟩
  by_cases eq : i=n <;> simp [bumped,eq]

theorem overlap {A B C : Finset ℝ} {k : ℕ} (sub : A ⊆ C) (sub' : B ⊆ C)
    (small : C.card ≤ B.card+k) : partialRecord A (A ∩ B) k := by
  refine ⟨inter_subset_left,?_⟩
  have le : A \ (A ∩ B) ⊆ C \ B := by
    intro i hi
    obtain ⟨a,n⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨sub a,fun b => n (mem_inter.mpr ⟨a,b⟩)⟩
  apply (card_le_card le).trans
  have := card_sdiff_add_card_eq_card sub'
  omega

end BinarySlices

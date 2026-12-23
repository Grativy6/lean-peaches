import BundleExact

noncomputable section
namespace Stripes.Bundle
open Finset Slide Filter Topology Window.Roots
open scoped Classical

/-- One shift simultaneously copies the exact original census and the
    later 44-position full block. The roots themselves may move. -/
def Echo (x : ℕ) :=
  (∀ k ≤ 2048, (places (k+x)).card+(if Run.predicts k then 2 else 0)=k+x) ∧
    fullBlock (6063+x)

def rows := range 2049 ∪ Ico 6063 6107

theorem repeats_iff (x : ℕ) : Repeats rows x ↔ Echo x := by
  constructor
  · intro yes
    constructor
    · intro k low
      have mem : k ∈ rows := mem_union_left _ (mem_range.mpr (by omega))
      have same := yes k mem
      unfold deficit at same
      have a := Density.root_cap k
      have b := Density.root_cap (k+x)
      have := exact_census low
      omega
    intro j lt
    have mem : 6063+j ∈ rows := mem_union_right _ (mem_Ico.mpr (by omega))
    rw [add_right_comm]
    exact keeps_full yes mem (full_6063 j lt)
  intro both k mem
  unfold deficit
  rcases mem_union.mp mem with inside|later
  · have lt := mem_range.mp inside
    have one := exact_census (k:=k) (by omega)
    have two := both.1 k (by omega)
    omega
  obtain ⟨lo,hi⟩ := mem_Ico.mp later
  have one := full_6063 (k-6063) (by omega)
  have two := both.2 (k-6063) (by omega)
  rw [Nat.add_sub_of_le lo] at one
  rw [add_right_comm,Nat.add_sub_of_le lo] at two
  rw [one,two,Nat.sub_self,Nat.sub_self]

theorem exact_recurrence :
    Tendsto (fun N : ℕ => (((range N).filter fun m => Echo (2^m)).card:ℝ)/N) atTop (𝓝 1) := by
  have law := density_one rows
  simpa only [copies,repeats_iff] using law

theorem longest_recurrence :
    Tendsto (fun N : ℕ => ((goodExponents 6063 N).card:ℝ)/N) atTop (𝓝 1) :=
  at_6063 full_6063

theorem every_modulus (M start : ℕ) (pos : 0 < M) :
    ∃ x > start, M ∣ x ∧ Echo x := by
  obtain ⟨x,big,multiple,agree⟩ := arithmetic rows M pos start
  exact ⟨x,big,multiple,(repeats_iff _).mp agree⟩

end Stripes.Bundle

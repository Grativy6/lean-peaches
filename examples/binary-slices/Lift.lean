import Resolution

/-! Sufficient local conditions for the same ordering as 2,3,4,8,...
Add the next weight just below the preceding total. -/
namespace BinarySlices
open Finset

variable {r : ℕ → ℝ} {n i : ℕ} {d : ℝ}

noncomputable def raised (r : ℕ → ℝ) (d : ℝ) (i : ℕ) := edge i * d + r i

theorem raised_sum (r : ℕ → ℝ) (d : ℝ) (i : ℕ) (lo : 2 ≤ i) :
    mass (raised r d) (range i) = (2^i+1)*d + mass r (range i) := by
  rw [← (edge_works i lo).1]
  simp only [mass,raised,sum_add_distrib,sum_mul]

theorem Rules.increasing (h : Rules r n) (pos : 0 < d) :
    StrictMonoOn (raised r d) (range n) := by
  have aux (j : ℕ) (hj : j < n) : r 0 ≤ r j ∧ ∀ i < j, r i ≤ r j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases z : j = 0
      · simp [z]
      by_cases one : j = 1
      · subst j
        exact ⟨h.2.1,fun i hi => by rw [show i=0 by omega]; exact h.2.1⟩
      have from_one (i : ℕ) (hi : i < j) (nz : i ≠ 0) : r i ≤ r j := by
        have s : 0 ∈ range j := mem_range.mpr (by omega)
        have total : mass r ((range j).erase 0) + r 0 = mass r (range j) := sum_erase_add _ _ s
        have v : r i ≤ mass r ((range j).erase 0) :=
          single_le_sum (f := r) (fun k hk =>
            h.1.trans (ih k (mem_range.mp (mem_erase.mp hk).2) (by
              have := mem_range.mp (mem_erase.mp hk).2
              omega)).1) (mem_erase.mpr ⟨nz,mem_range.mpr hi⟩)
        linarith [(h.2.2 j (by omega) hj).1]
      have base := h.2.1.trans (from_one 1 (by omega) (by decide))
      exact ⟨base,fun i hi => by by_cases eq : i=0; exact eq ▸ base; exact from_one i hi eq⟩
  intro i hi j hj lt
  have inc : edge i < edge j := by
    by_cases small : j ≤ 1
    · rw [show i=0 by omega,show j=1 by omega];norm_num [edge]
    rw [beyond (by omega : 2 ≤ j)]
    by_cases first : i ≤ 1
    · have hi4 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ j)
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num [edge] <;> linarith
    rw [beyond (by omega : 2 ≤ i)]
    exact pow_lt_pow_right₀ (by norm_num) lt
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right inc pos)
    ((aux j (mem_range.mp hj)).2 i lt)

theorem Rules.position (h : Rules r n) {i : ℕ} (lo : 2 ≤ i) (hi : i < n) (d : ℝ) :
    mass (raised r d) (range i) - raised r d 0 + d ≤ raised r d i ∧
    raised r d i + d ≤ mass (raised r d) (range i) := by
  rw [raised_sum r d i lo]
  simp only [raised,beyond lo, show edge 0 = 2 by norm_num [edge]]
  obtain ⟨a,b⟩ := h.2.2 i lo hi
  constructor <;> linarith

theorem Rules.minimum (h : Rules r n) (pos : 0 < d)
    {A : Finset ℕ} (ha : A ⊆ range n) (live : A.Nonempty) :
    2*d ≤ raised r d 0 ∧ raised r d 0 ≤ mass (raised r d) A := by
  obtain ⟨x,hx⟩ := live
  have first : 0 ∈ range n := mem_range.mpr (by have := mem_range.mp (ha hx);omega)
  have ge : 2*d ≤ raised r d 0 := by
    rw [raised,show edge 0=2 by norm_num [edge]]
    linarith [h.1]
  have small : ∀ i ∈ A, raised r d 0 ≤ raised r d i :=
    fun i hi => (h.increasing pos).monotoneOn first (ha hi) (Nat.zero_le _)
  exact ⟨ge,(small x hx).trans (single_le_sum (f := raised r d)
    (fun i hi => by linarith [small i hi]) hx)⟩

theorem Rules.keep (h : Rules r n) (pos : 0 < d) {A B : Finset ℕ}
    (hi : i < n) (ha : A ⊆ range i) (hb : B ⊆ range n) (mem : i ∈ B) :
    mass (raised r d) A + d ≤ mass (raised r d) B ∨
      mass (raised r d) B + d ≤ mass (raised r d) A := by
  let v := raised r d
  have inc : range i ⊆ range n := range_mono hi.le
  have non (j : ℕ) (hj : j ∈ range n) : 0 ≤ v j := by
    have z := h.minimum pos (singleton_subset_iff.mpr hj) (singleton_nonempty _)
    rw [show mass (raised r d) {j} = v j by simp [mass,v]] at z
    change 0 ≤ v j
    linarith [z.1,z.2]
  have right : v i ≤ mass v B := single_le_sum (f := v) (fun j hj => non j (hb hj)) mem
  have left : mass v A ≤ mass v (range i) :=
    sum_le_sum_of_subset_of_nonneg ha (fun j hj _ => non j (inc hj))
  change mass v A + d ≤ mass v B ∨ mass v B + d ≤ mass v A
  by_cases small : i < 2
  · have short : mass v (range i) + d ≤ v i := by
      have z := h.1
      have o := h.2.1
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        norm_num [mass,v,raised,edge] <;> linarith
    left
    linarith
  have up : mass v (range i) - v 0 + d ≤ v i ∧ v i + d ≤ mass v (range i) :=
    h.position (by omega) hi d
  by_cases all : A = range i
  · rw [all]
    by_cases alone : B = {i}
    · right
      simpa [alone,mass] using up.2
    have live : (B.erase i).Nonempty := by
      by_contra! empty
      have eq := insert_erase mem
      rw [empty] at eq
      exact alone eq.symm
    have low : v 0 ≤ mass v (B.erase i) :=
      (h.minimum pos ((erase_subset _ _).trans hb) live).2
    have join : v i + mass v (B.erase i) = mass v B := add_sum_erase _ _ mem
    left
    linarith [up.1]
  have live : (range i \ A).Nonempty :=
    sdiff_nonempty.mpr (fun s => all (Subset.antisymm ha s))
  have low : v 0 ≤ mass v (range i \ A) :=
    (h.minimum pos (sdiff_subset.trans inc) live).2
  have join : mass v (range i \ A) + mass v A = mass v (range i) := sum_sdiff ha
  left
  linarith [up.1]

theorem Rules.separated (h : Rules r n) (pos : 0 < d) : apart (raised r d) (range n) d := by
  intro A ha B hb diff
  let v := raised r d
  let U := A \ B
  let W := B \ A
  have u : U ⊆ range n := sdiff_subset.trans ha
  have w : W ⊆ range n := sdiff_subset.trans hb
  have live : (U ∪ W).Nonempty := by
    by_cases sub : A ⊆ B
    · exact (sdiff_nonempty.mpr (fun s => diff (Subset.antisymm sub s))).mono subset_union_right
    exact (sdiff_nonempty.mpr sub).mono subset_union_left
  obtain ⟨i,hi,top⟩ := exists_max_image (U ∪ W) id live
  have before (M : Finset ℕ) (le : M ⊆ U ∪ W) (no : i ∉ M) : M ⊆ range i := by
    intro j hj
    have b : j ≤ i := top j (le hj)
    exact mem_range.mpr (lt_of_le_of_ne b (fun e => no (e ▸ hj)))
  have idA : mass v U + mass v (A ∩ B) = mass v A := by
    unfold mass U
    rw [← Finset.sdiff_inter_self_left A B]
    exact sum_sdiff inter_subset_left
  have idB : mass v W + mass v (A ∩ B) = mass v B := by
    rw [inter_comm]
    unfold mass W
    rw [← Finset.sdiff_inter_self_left B A]
    exact sum_sdiff inter_subset_left
  have sep : mass v U + d ≤ mass v W ∨ mass v W + d ≤ mass v U := by
    rcases mem_union.mp hi with x|x
    · exact (h.keep pos (mem_range.mp (u x))
        (before W subset_union_right (fun y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1)) u x).symm
    exact h.keep pos (mem_range.mp (w x))
      (before U subset_union_left (fun y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1)) w x
  change mass v A + d ≤ mass v B ∨ mass v B + d ≤ mass v A
  rcases sep with x|x
  · left;linarith
  right;linarith

#print axioms Rules.increasing
#print axioms Rules.separated
end BinarySlices

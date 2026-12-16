import TwoSpare

/-! Recover the weights from the set of distinct readings.
The two experiments may use different names for their visits. -/
namespace BinarySlices
open Finset

noncomputable def spectrum {V : Type} (w : V → ℝ) (S : Finset V) :=
  S.powerset.image (mass w)

variable {V U : Type} {w : V → ℝ} {v : U → ℝ}
  {S : Finset V} {T : Finset U} {x d e : ℝ}

theorem distinct (pos : 0 < d) (h : apart w S d) :
    Set.InjOn (mass w) ↑S.powerset := by
  intro A ha B hb eq
  by_contra diff
  rcases h A (mem_powerset.mp ha) B (mem_powerset.mp hb) diff with a|a <;> linarith

theorem unique_weight (pos : 0 < d) (h : apart w S d) :
    Set.InjOn w ↑S := by
  intro i hi j hj eq
  have same := distinct pos h (mem_powerset.mpr (singleton_subset_iff.mpr hi))
    (mem_powerset.mpr (singleton_subset_iff.mpr hj))
    (show mass w {i} = mass w {j} by simpa [mass] using eq)
  simpa using same

theorem attained : x ∈ spectrum w S ↔ ∃ A ⊆ S, mass w A = x := by
  simp only [spectrum,mem_image,mem_powerset]

theorem as_values (pos : 0 < d) (sep : apart w S d) (A : Finset V) (sub : A ⊆ S) :
    ∑ t ∈ A.image w, t = mass w A := by
  rw [sum_image]
  · rfl
  intro i hi j hj eq
  exact unique_weight pos sep (sub hi) (sub hj) eq

/-- If x is a weight in the first experiment and only a sum in the
second, a smaller weight of the second must be missing from the first. -/
theorem smaller_witness (pos : 0 < d) (sep : apart w S d)
    (pos' : 0 < e) (sep' : apart v T e) (non : ∀ j ∈ T, 0 ≤ v j)
    (same : spectrum w S = spectrum v T) (seen : x ∈ S.image w) (lost : x ∉ T.image v) :
    ∃ y ∈ T.image v, y ∉ S.image w ∧ y < x := by
  classical
  obtain ⟨i,hi,rfl⟩ := mem_image.mp seen
  have sx : w i ∈ spectrum v T := by
    rw [←same,attained]
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp [mass]⟩
  obtain ⟨B,sub,eq⟩ := attained.mp sx
  by_contra! no
  have cover : B.image v ⊆ S.image w := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have le : v j ≤ mass v B := single_le_sum (f:=v) (fun k hk => non k (sub hk)) hj
    have mem := mem_image_of_mem v (sub hj)
    by_contra miss
    have ge := no _ mem miss
    have equal := le_antisymm (le.trans_eq eq) ge
    exact lost (equal ▸ mem)
  let A := S.filter fun j => w j ∈ B.image v
  have ins : A ⊆ S := filter_subset ..
  have same_set : A.image w = B.image v := by
    ext y
    constructor
    · intro l
      obtain ⟨j,hj,rfl⟩ := mem_image.mp l
      exact (mem_filter.mp hj).2
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (cover h)
    exact mem_image_of_mem w (mem_filter.mpr ⟨hj,h⟩)
  have clash : mass w A = mass w {i} := by
    rw [←as_values pos sep A ins,same_set,as_values pos' sep' B sub,eq]
    simp [mass]
  have only : A = {i} := distinct pos sep (mem_powerset.mpr ins)
    (mem_powerset.mpr (singleton_subset_iff.mpr hi)) clash
  have self : i ∈ A := by rw [only];simp
  exact lost (image_subset_image sub (mem_filter.mp self).2)

theorem recover_weights (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d) (sep : apart w S d)
    (non' : ∀ j ∈ T, 0 ≤ v j) (pos' : 0 < e) (sep' : apart v T e)
    (same : spectrum w S = spectrum v T) : S.image w = T.image v := by
  classical
  let diffs := (S.image w \ T.image v) ∪ (T.image v \ S.image w)
  by_contra notSame
  have live : diffs.Nonempty := by
    by_contra empty
    have nothing := not_nonempty_iff_eq_empty.mp empty
    apply notSame
    ext z
    have : z ∉ diffs := by rw [nothing];simp
    rw [mem_union,mem_sdiff,mem_sdiff] at this
    tauto
  obtain ⟨x,hx,low⟩ := exists_min_image diffs id live
  rw [mem_union,mem_sdiff,mem_sdiff] at hx
  rcases hx with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨y,c,f,lt⟩ := smaller_witness pos sep pos' sep' non' same a b
    exact lt.not_ge (low _ (mem_union.mpr (.inr (mem_sdiff.mpr ⟨c,f⟩))))
  obtain ⟨y,c,f,lt⟩ := smaller_witness pos' sep' pos sep non same.symm a b
  exact lt.not_ge (low _ (mem_union.mpr (.inl (mem_sdiff.mpr ⟨c,f⟩))))

#print axioms recover_weights
end BinarySlices

import Unique

/-! The total is supplied separately. A surviving reading and its
reflection account for two complementary subsets of the same source. -/
namespace BinarySlices
open Finset

noncomputable def restore (t : ℝ) (R : Finset ℝ) := R ∪ R.image (fun x => t - x)

variable {V U : Type} {S : Finset V} {T : Finset U} {w : V → ℝ} {v : U → ℝ}
  {d e : ℝ} {R : Finset ℝ}

theorem reflection {a : ℝ} (h : a ∈ spectrum w S) : mass w S - a ∈ spectrum w S := by
  classical
  obtain ⟨A,sub,rfl⟩ := attained.mp h
  have total : mass w (S \ A) + mass w A = mass w S := sum_sdiff sub
  exact attained.mpr ⟨_,sdiff_subset,by linarith⟩

theorem paired (live : S.Nonempty) (pos : 0 < d) (sep : apart w S d)
    {a : ℝ} (h : a ∈ spectrum w S) : a ≠ mass w S-a := by
  classical
  obtain ⟨A,sub,rfl⟩ := attained.mp h
  have total : mass w (S \ A) + mass w A = mass w S := sum_sdiff sub
  intro same
  have eq : A = S \ A := distinct pos sep (mem_powerset.mpr sub)
    (mem_powerset.mpr sdiff_subset) (by linarith)
  obtain ⟨i,hi⟩ := live
  have atI := Finset.ext_iff.mp eq i
  rw [mem_sdiff] at atI
  tauto

def partialRecord (X R : Finset ℝ) (k : ℕ) := R ⊆ X ∧ (X \ R).card ≤ k

theorem one_missing (live : S.Nonempty) (pos : 0 < d) (sep : apart w S d)
    (ok : partialRecord (spectrum w S) R 1) :
    restore (mass w S) R = spectrum w S := by
  obtain ⟨sub,count⟩ := ok
  ext a
  rw [restore,mem_union,mem_image]
  constructor
  · rintro (h|⟨x,hx,rfl⟩)
    · exact sub h
    exact reflection (sub hx)
  intro h
  by_cases kept : a ∈ R
  · exact .inl kept
  have other : mass w S-a ∈ R := by
    by_contra lost
    exact paired live pos sep h (Finset.card_le_one.mp count _
      (mem_sdiff.mpr ⟨h,kept⟩) _ (mem_sdiff.mpr ⟨reflection h,lost⟩))
  exact .inr ⟨_,other,by ring⟩

theorem one_loss_weights (live : S.Nonempty) (non : ∀ i ∈ S, 0 ≤ w i)
    (pos : 0 < d) (sep : apart w S d) (ok : partialRecord (spectrum w S) R 1)
    (other : T.Nonempty) (non' : ∀ j ∈ T, 0 ≤ v j)
    (pos' : 0 < e) (sep' : apart v T e) (ok' : partialRecord (spectrum v T) R 1)
    (total : mass w S = mass v T) : S.image w = T.image v := by
  apply recover_weights non pos sep non' pos' sep'
  rw [←one_missing live pos sep ok,total,one_missing other pos' sep' ok']

#print axioms one_loss_weights
end BinarySlices

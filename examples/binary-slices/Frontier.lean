import Triplet

/-! Sharp gap as a function of the exact amount of the circle shared
by two or more of the three fixed masks. -/
namespace SharedSlices
open Masks

noncomputable def binary (d o : ℝ) : Masks := ⟨d,2*d,4*d,0,0,0,o⟩

/-- Three equal pair-only regions of mass x each. -/
noncomputable def pairs (d x t : ℝ) : Masks :=
  ⟨2*d-x,3*d-x,4*d-x,x,x,x,t⟩

theorem binary_works {o d : ℝ} (non : 0 ≤ o) (pos : 0 ≤ d) (cap : 7*d+o ≤ 1) :
    (binary d o).valid o ∧ (binary d o).resolves d := by
  constructor
  · simp [valid,used,overlap,binary]
    repeat' first | apply And.intro | linarith
  simp [resolves,levels,binary,List.pairwise_cons,apart]
  repeat' first | apply And.intro | left; linarith | right; linarith

theorem pairs_work {o d x t : ℝ} (non : 0 ≤ x) (small : x ≤ d) (extra : 0 ≤ t)
    (mass : 3*x+t = o) (cap : 9*d+t ≤ 1) :
    (pairs d x t).valid o ∧ (pairs d x t).resolves d := by
  constructor
  · simp [valid,used,overlap,pairs]
    repeat' first | apply And.intro | linarith
  simp [resolves,levels,pairs,List.pairwise_cons,apart]
  repeat' first | apply And.intro | left; linarith

/-- All real overlap and gap requests, including the zero-gap endpoint. -/
theorem feasible {o d : ℝ} (non : 0 ≤ o) (pos : 0 ≤ d) :
    (∃ m : Masks, m.valid o ∧ m.resolves d) ↔
    6*d+o ≤ 1 ∧ (7*d+o ≤ 1 ∨ 9*d ≤ 1) := by
  constructor
  · rintro ⟨m,ok,gap⟩
    exact limit ok gap
  rintro ⟨six,seven|nine⟩
  · exact ⟨_,binary_works non pos seven⟩
  rcases le_total o (3*d) with low|high
  · exact ⟨pairs d (o/3) 0,pairs_work (by linarith) (by linarith)
      le_rfl (by linarith) (by linarith)⟩
  exact ⟨pairs d d (o-3*d),pairs_work pos le_rfl (by linarith)
    (by linarith) (by linarith)⟩

noncomputable def best (o : ℝ) : ℝ :=
  if o ≤ 2/9 then (1-o)/7 else if o ≤ 1/3 then 1/9 else (1-o)/6

theorem frontier {o : ℝ} (non : 0 ≤ o) (cap : o ≤ 1) :
    IsGreatest {d : ℝ | 0 ≤ d ∧ ∃ m : Masks, m.valid o ∧ m.resolves d} (best o) := by
  have pos : 0 ≤ best o := by unfold best; split_ifs <;> linarith
  constructor
  · refine ⟨pos,(feasible non pos).mpr ?_⟩
    unfold best
    split_ifs
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
  rintro d ⟨nn,realized⟩
  obtain ⟨six,other⟩ := (feasible non nn).mp realized
  unfold best
  split_ifs <;> rcases other with a|a <;> linarith

#print axioms feasible
#print axioms frontier
end SharedSlices

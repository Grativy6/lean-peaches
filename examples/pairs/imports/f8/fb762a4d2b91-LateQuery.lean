import OneQuery
namespace Window.Drift
open Window.K Window.Warning Window.Samples Window.Settling Window.Derivative Window.Missing Finset

-- If the operator can inspect only the later reading, the two reference
-- supports change. Their difference gives every valid question.
def afterTest (N w r : ℕ) :=
  ∀ d e t : ℕ, 8≤d → d<e →
    ((rows d (d-1+t)=rows e (e-1+t) ∧ ¬visible e w N r) ↔ 12≤d)

theorem earlier (N w r : ℕ) :
    guard N w r ↔ visible 9 w N r ∧ ¬visible 12 w N r := by
  constructor
  · intro h
    refine ⟨?_,((h 12 13 0 (by decide) (by decide)).mpr le_rfl).2⟩
    by_contra no
    exact (by decide : ¬12≤9) ((h 9 11 0 (by decide) (by decide)).mp
      ⟨(repeat_iff (by decide) (by decide) 0).mpr (Or.inr ⟨rfl,rfl⟩),no⟩)
  · rintro ⟨yes,no⟩ d e t hd h
    rw [repeat_iff hd h]
    constructor
    · rintro ⟨a|⟨rfl,rfl⟩,b⟩
      · exact a
      · exact (b yes).elim
    · intro lo
      exact ⟨Or.inl lo,fun p => no (stronger lo _ _ _ p)⟩

theorem later_test (N w r : ℕ) :
    afterTest N w r ↔ visible 11 w N r ∧ ¬visible 13 w N r := by
  constructor
  · intro h
    refine ⟨?_,((h 12 13 0 (by decide) (by decide)).mpr le_rfl).2⟩
    by_contra no
    exact (by decide : ¬12≤9) ((h 9 11 0 (by decide) (by decide)).mp
      ⟨(repeat_iff (by decide) (by decide) 0).mpr (Or.inr ⟨rfl,rfl⟩),no⟩)
  · rintro ⟨yes,no⟩ d e t hd h
    rw [repeat_iff hd h]
    constructor
    · rintro ⟨a|⟨rfl,rfl⟩,b⟩
      · exact a
      · exact (b yes).elim
    · intro lo
      exact ⟨Or.inl lo,fun p => no (stronger (by omega : 13≤e) _ _ _ p)⟩

theorem exact_late {w : ℕ} (N r : ℕ) (h : w≤10) :
    afterTest N w r ↔ w=10 ∧ (r=293 ∨ r=541 ∨ r=549 ∨ r=605) := by
  rw [later_test,visible,visible]
  rcases h.eq_or_lt with e|u
  · subst w
    have exc : front46.toFinset \ proj seeds46 10 = {293,541,549,605} := by decide +kernel
    have low : support 46 10 11 N = front46.toFinset :=
      (exact_sieve (p:=5) (s:=5) (by decide) (by decide) N).trans (congrArg List.toFinset sieve46)
    rw [low,width10 le_rfl,←mem_sdiff,exc]
    simp only [mem_insert,mem_singleton,true_and]
  · rw [projected46 (by omega) (by decide),projected46 (by omega) (by decide)]
    simp [u.ne]

end Window.Drift

import WholeTail
namespace Window.Witness

def cutoff (k e u a : ℕ) := start k e u a (linearPart k e u a) (2*lead e u a)

theorem all_later {k e u a : ℕ} (h : Pass k e u a) (v : ℕ) (large : cutoff k e u a ≤ v) :
    Possible k e u a v :=
  sufficient (peak h) large

theorem budget_iff (k e u a : ℕ) (hk : 3≤k) (he : 2≤e) :
    (∃ v, Possible k e u a v) ↔ Pass k e u a :=
  ⟨fun ⟨_,h⟩ => necessary hk he h,fun h => ⟨_,all_later h _ le_rfl⟩⟩

theorem unbounded_iff (k e u a : ℕ) (hk : 3≤k) (he : 2≤e) :
    (∃ N, ∀ v≥N, Possible k e u a v) ↔ Pass k e u a := by
  refine ⟨fun ⟨N,ok⟩ => ?_,fun h => ⟨_,all_later h⟩⟩
  exact necessary hk he (ok N le_rfl)

theorem more_at {k e u a b v : ℕ} (h : Possible k e u a v) (le : a≤b) :
    Possible k e u b v := by
  obtain ⟨m,j,d,L,h⟩ := h
  refine ⟨m,j,d,L,h.positive,h.room,h.pigeon,h.later,?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have t := Nat.mul_le_mul_left r h.short.le
  nlinarith only [h.shared,t]

theorem upward {k e u a b : ℕ} (hk : 3≤k) (he : 2≤e) (h : Pass k e u a)
    (le : a≤b) : Pass k e u b :=
  necessary hk he (more_at (all_later h _ le_rfl) le)

theorem exact_minimum {k e u b : ℕ} (hk : 3≤k) (he : 2≤e)
    (good : Pass k e u (b+1)) (bad : ¬ Pass k e u b) (a : ℕ) :
    (∃ N, ∀ v≥N, Possible k e u a v) ↔ b+1≤a := by
  rw [unbounded_iff _ _ _ _ hk he]
  exact ⟨fun h => lt_of_not_ge (fun le => bad (upward hk he h le)),upward hk he good⟩

end Window.Witness

import RateBins

/- Equal bins are anchored at zero. Changing their number moves
   their boundaries. Even a finer scale can lose a distinction. -/
namespace BinTrial
open RateBins Pace PaceTrial

def alias19 (q r f : ℕ) :=
  (0<f ∧ f≤r ∧ r≤18 ∧ f<18) ∧ bin q r f=bin q 19 (f+1)

instance (q r f) : Decidable (alias19 q r f) := by unfold alias19;infer_instance

theorem test (q : ℕ) (v : 0<q) :
    resolves 18 q ↔ ∀ r f : Fin 19, ¬alias19 q r.val f.val := by
  refine ⟨fun p r f z => p.2 _ _ z.1 z.2,fun g => ⟨v,?_⟩⟩
  intro r f h e
  have x := h.2.2.1
  have y := h.2.2.2
  exact g ⟨r,by omega⟩ ⟨f,by omega⟩ ⟨h,e⟩

/- Five concrete pairs suffice to disqualify every smaller dial. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem first :
    resolves 18 165 ∧ ∀ q, resolves 18 q → 165≤q := by
  have fail : ∀ q : Fin 165, alias19 q.val 18 17 ∨ alias19 q.val 17 9 ∨
      alias19 q.val 10 1 ∨ alias19 q.val 14 3 ∨ alias19 q.val 15 4 := by decide
  refine ⟨(test 165 (by decide)).mpr (by decide),?_⟩
  intro q a
  by_contra! h
  have z : ∀ r f, ¬alias19 q r f := fun _ _ b => a.2 _ _ b.1 b.2
  rcases fail ⟨q,h⟩ with b|b|b|b|b <;> exact z _ _ b

theorem more : ¬resolves 18 166 := by
  intro p
  exact p.2 17 8 (by unfold armed;decide) (by decide)

set_option maxHeartbeats 800000 in
theorem byte : ∀ r f, alias19 256 r f ↔ r=16 ∧ f=5 := by
  have a : ∀ r f : Fin 19, alias19 256 r.val f.val ↔ r.val=16 ∧ f.val=5 := by decide
  intro r f
  constructor
  · intro g
    obtain ⟨_,_,u,v⟩ := g.1
    exact (a ⟨r,by omega⟩ ⟨f,by omega⟩).mp g
  rintro ⟨rfl,rfl⟩
  decide

theorem binary (b : ℕ) : resolves 18 (2^b) ↔ 9≤b := by
  constructor
  · intro h
    by_contra! u
    have v := first.2 _ h
    by_cases x : b=8
    · subst b
      have z := (byte 16 5).mpr ⟨rfl,rfl⟩
      exact h.2 _ _ z.1 z.2
    have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤7)
    omega
  intro e
  apply enough nineteen (by decide)
  exact lt_of_lt_of_le (by decide : 18*18<2^9) (Nat.pow_le_pow_right (by decide) e)

theorem guarantee : ¬resolves 18 324 ∧ ∀ q, 325≤q → resolves 18 q :=
  ⟨last_bad (by decide),fun _ h => enough nineteen (by decide) h⟩

end BinTrial

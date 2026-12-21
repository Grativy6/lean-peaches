import WatchPrice

/- Turn the consistency condition into a machine with just a public
   clock, the old state and the next input. There is no balance input.
   All states and balances in the trace start at time zero. -/
noncomputable section
namespace Controller
open Online PrivateState

structure Machine (S : Type) where
  start : S
  step : ℕ → S → Bool → ℝ × S

variable {S : Type}

def represents (n : ℕ) (F : Profile) (r : History → S) (m : Machine S) :=
  m.start = r [] ∧ ∀ h : History, h.length<n → ∀ b,
    m.step h.length (r h) b = (pay F h b,r (h++[b]))

theorem realization {n : ℕ} {F : Profile} {r : History → S} :
    consistent n F r ↔ ∃ m, represents n F r m := by
  constructor
  · intro h
    let seen (i : ℕ) (s : S) := ∃ a : History, a.length=i ∧ r a=s
    classical
    let step (i : ℕ) (s : S) (b : Bool) :=
      if q : seen i s then (pay F (Classical.choose q) b,r ((Classical.choose q)++[b]))
      else (0,s)
    refine ⟨⟨r [],step⟩,rfl,?_⟩
    intro x l b
    change step x.length (r x) b = _
    have p : seen x.length (r x) := ⟨x,rfl,rfl⟩
    unfold step
    rw [dite_eq_left p]
    obtain ⟨len,eq⟩ := Classical.choose_spec p
    have a := h _ _ len (len.trans_lt l) eq b
    exact Prod.ext a.1 a.2
  · rintro ⟨m,_,e⟩ a b t l eq u
    have x := e a l u
    have y := e b (t.symm.trans_lt l) u
    rw [t,eq] at x
    have z := x.symm.trans y
    exact ⟨congrArg Prod.fst z,congrArg Prod.snd z⟩

theorem width (n k : ℕ) (F : Profile) :
    (∃ (m : Machine (Fin k)) (r : History → Fin k), represents n F r m) ↔
    ∀ i, i ≤ n → (rows n F i).card ≤ k := by
  rw [← exact_width]
  constructor
  · rintro ⟨m,r,h⟩
    exact ⟨r,realization.mpr ⟨m,h⟩⟩
  · rintro ⟨r,h⟩
    obtain ⟨m,g⟩ := realization.mp h
    exact ⟨m,r,g⟩

/-- Given a valid ledger, this controller realizes its actual updates.
    Even knowing the final profile forces these increments. -/
theorem executes {n : ℕ} {F w : Profile} {r : History → S} {p : Policy}
    {m : Machine S} (c : represents n F r m) (v : Valid n w p) (s : reports n F p)
    (h : History) (l : h.length<n) (b : Bool) :
    p h + (m.step h.length (r h) b).1 = p (h++[b]) ∧
    (m.step h.length (r h) b).2 = r (h++[b]) := by
  rw [c.2 h l b,number_paid,determined v s h l.le,
    determined v s (h++[b]) (by simp;omega)]
  exact ⟨by simp,rfl⟩

theorem zero_states (n : ℕ) (F : Profile) : ¬ ∃ m : Machine (Fin 0),
    ∃ r, represents n F r m := by
  rintro ⟨m,_⟩
  exact Fin.elim0 m.start

end Controller

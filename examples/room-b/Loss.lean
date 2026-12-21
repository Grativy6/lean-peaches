import GapWord

/- How much time is needed before the order of two different futures
   can disappear? No clock weights or stopping mechanism occur here. -/
namespace Loss
open GapWord

def swap (b : ℕ) (e : Bool) : Word := List.replicate b true ++ [e,!e]

theorem common_count (u p : Word) : changes (u++p) = changes u + changes p := by
  induction u with
  | nil => simp [changes]
  | cons e u ih => cases e <;> simp [changes,ih,Nat.add_right_comm]

theorem two {u v : Word} (length : u.length=v.length) (diff : u ≠ v)
    (equal : changes u = changes v) : 2 ≤ u.length := by
  by_contra! small
  have l : u.length = 0 ∨ u.length = 1 := by omega
  rcases l with e|e
  · exact diff (by simp [List.length_eq_zero_iff.mp e,List.length_eq_zero_iff.mp (length.symm.trans e)])
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (length.symm.trans e)
  cases a <;> cases b <;> simp [changes] at diff equal

theorem pair {u : Word} (l : u.length = 2) : ∃ a b, u=[a,b] := by
  cases u with
  | nil => simp at l
  | cons a u =>
    obtain ⟨b,e⟩ := List.length_eq_one_iff.mp (Nat.succ.inj l)
    exact ⟨a,b,by rw [e]⟩

theorem two_exact {u v : Word} (length : u.length=v.length) (diff : u ≠ v)
    (equal : changes u = changes v) (tight : u.length = 2) :
    ∃ e, u=swap 0 e ∧ v=swap 0 (!e) := by
  have t := length.symm.trans tight
  obtain ⟨a,b,rfl⟩ := pair tight
  obtain ⟨c,d,rfl⟩ := pair t
  cases a <;> cases b <;> cases c <;> cases d <;> simp [changes,swap] at diff equal ⊢

theorem forced {p u v : Word} {b : ℕ} (len : u.length=v.length) (diff : u≠v)
    (same : agrees b (u++p) (v++p)) :
    b+2 ≤ u.length ∧ p.length+b+2 ≤ max (last (u++p)) (last (v++p)) ∧
      (u.length=b+2 → ∃ e, u=swap b e ∧ v=swap b (!e)) := by
  induction u generalizing b v with
  | nil => exact (diff (by simp [List.length_eq_zero_iff.mp len.symm])).elim
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      have more : u.length=v.length := Nat.succ.inj len
      have count : changes (a::u) = changes (c::v) := by
        simpa only [common_count,Nat.add_right_cancel_iff] using same.1
      by_cases holds : a=false ∧ c=false
      · obtain ⟨rfl,rfl⟩ := holds
        have d : u≠v := fun e ↦ diff (by rw [e])
        have prior : agrees b (u++p) (v++p) := same
        obtain ⟨l,g,_⟩ := ih more d prior
        exact ⟨by simp;omega,g,by simp;omega⟩
      cases b with
      | zero =>
        have low := two len diff count
        refine ⟨low,?_,two_exact len diff count⟩
        cases a <;> cases c <;> simp [last] at holds low ⊢ <;> omega
      | succ b =>
        have order := latest same
        have fired : a=true ∧ c=true := by
          have hu := in_range (u++p)
          have hv := in_range (v++p)
          cases a <;> cases c <;> simp [last] at order hu hv holds ⊢ <;> omega
        obtain ⟨rfl,rfl⟩ := fired
        have d : u≠v := fun e ↦ diff (by rw [e])
        have prior : agrees b (u++p) (v++p) := by
          simpa only [agrees,List.cons_append,changes,dates,List.take_succ_cons,
            Nat.add_right_cancel_iff,List.cons.injEq,List.length_append,more,true_and,
            and_self,eq_self] using same
        obtain ⟨l,_,pattern⟩ := ih more d prior
        refine ⟨by simp;omega,by simp [last];omega,?_⟩
        intro t
        obtain ⟨e,h,k⟩ := pattern (by simp at t;omega)
        exact ⟨e,by simp [h,swap,List.replicate_succ],by simp [k,swap,List.replicate_succ]⟩

end Loss

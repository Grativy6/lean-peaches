import Distance

/-! Budget of a follow-up conversation. A useful reply spends at least
one mark. There is always a possible answer that spends at most one while
leaving two live explanations, unless their last two marks are all that remain. -/
namespace MissingReply

theorem resolved_iff (s : Stock) : resolved s ↔
    (s 0 = 0 ∨ s 1 = 0) ∧ (s 0 = 0 ∨ s 2 = 0) ∧ (s 1 = 0 ∨ s 2 = 0) := by
  constructor
  · intro h
    have n01 := mt (fun (p : 0 < s 0 ∧ 0 < s 1) => h 0 1 p.1 p.2) (by decide)
    have n02 := mt (fun (p : 0 < s 0 ∧ 0 < s 2) => h 0 2 p.1 p.2) (by decide)
    have n12 := mt (fun (p : 0 < s 1 ∧ 0 < s 2) => h 1 2 p.1 p.2) (by decide)
    omega
  · intro h i j a b
    fin_cases i <;> fin_cases j <;> first | rfl | simp at a b; omega

theorem two_live {s : Stock} (h : ¬resolved s) :
    ∃ i j, i ≠ j ∧ 0 < s i ∧ 0 < s j := by
  by_contra! bad
  exact h fun i j a b => by
    by_contra ne
    exact (Nat.not_le.mpr b) (bad i j ne a)

theorem two_marks {s : Stock} (h : ¬resolved s) : 2 ≤ total s := by
  rw [resolved_iff] at h
  unfold total
  omega

theorem spends {s : Stock} {p : Model → Bool} {i j : Model}
    (a : 0 < s i) (b : 0 < s j) (diff : p i ≠ p j) (answer : Bool) :
    total (revise s p answer) + 1 ≤ total s := by
  have one : ∃ k, 0 < s k ∧ p k ≠ answer := by
    by_cases eq : p i = answer
    · exact ⟨j,b,fun e => diff (eq.trans e.symm)⟩
    exact ⟨i,a,eq⟩
  obtain ⟨k,live,err⟩ := one
  unfold total revise
  fin_cases k <;> simp at live err <;> rw [ite_eq_right err] <;> split_ifs <;> omega

theorem keeps {s : Stock} (h : ¬resolved s) (p : Model → Bool) :
    ∃ answer, total s ≤ total (revise s p answer) + 1 ∧
      (resolved (revise s p answer) → total s ≤ 2) := by
  rw [resolved_iff] at h
  have choices {P : Bool → Prop} (ok : P true ∨ P false) : ∃ b, P b := by
    rcases ok with u|u
    · exact ⟨true,u⟩
    · exact ⟨false,u⟩
  apply choices
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;>
    simp only [resolved_iff,total,revise,h0,h1,h2] <;> simp <;> omega

end MissingReply

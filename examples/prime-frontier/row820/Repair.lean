import Prices820

/-! Two repairs and the tight cost of a monotone roster at all budgets. -/
namespace PrimeWorkshop.Growth

def grow (payAtFour : Bool) : ℕ → Finset ℕ
  | 3 => if payAtFour then best 3 else early
  | 4 => if payAtFour then insert 271 nine else nine
  | k => best k

theorem valid_run (b : Bool) : run (grow b) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => cases b <;> decide +kernel
    | _+6 => exact Finset.Subset.refl _
  intro k
  match k with
  | 0 | 1 | 2 => exact ok _
  | 3 =>
    cases b
    · exact pay_early
    exact ok 3
  | 4 =>
    cases b
    · exact upper_four
    intro I legalI bad
    obtain ⟨p,hp,prime,d⟩ := upper_four I legalI bad
    exact ⟨p,Finset.mem_insert_of_mem hp,prime,d⟩
  | 5 => exact ok 5
  | _+6 => exact ok _

theorem bill (b : Bool) (k : ℕ) :
    (grow b k).card = price k + if k = (if b then 4 else 3) then 1 else 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases b <;> decide +kernel
  | k+6 =>
    have e : k+6 ≠ (if b then 4 else 3) := by split <;> omega
    rw [ite_eq_right e,Nat.add_zero]
    exact length _

theorem exact_slack (s : ℕ) :
    (∃ D, run D ∧ ∀ k, (D k).card ≤ price k+s) ↔ 1 ≤ s := by
  constructor
  · rintro ⟨D,h,cap⟩
    have a := cap 3
    have b := cap 4
    have fail := unavoidable h
    simp only [price] at a b
    omega
  intro enough
  exact ⟨grow true,valid_run _,fun k => by rw [bill];split_ifs <;> omega⟩

/-- If the price at six is met, neither 269 nor 809 can occur at three. -/
theorem later_excludes {D : ℕ → Finset ℕ} (h : run D)
    (low : (D 3).card=6) (optimal : (D 6).card=12) :
    D 3 = insert 271 core ∨ D 3 = insert 811 core := by
  have sub := h.1 (by decide : 3 ≤ 6)
  rw [fixed_later le_rfl (h.2 6) optimal] at sub
  have choices : ∀ R ∈ sixChoices, R ⊆ twelve →
      R = insert 271 core ∨ R = insert 811 core := by decide +kernel
  exact choices _ ((three low.le).mp (h.2 3)) sub

#print axioms valid_run
#print axioms bill
#print axioms exact_slack
#print axioms later_excludes

end PrimeWorkshop.Growth

import Earlier
import Repair
import Exchange
import Triangle

/-! Combine the uniform search for earlier rows with a separate obstruction.
The latter uses the recurrence for exact coefficients, the former Lucas digits. -/
namespace PrimeWorkshop.Frontier

theorem same_question (n k : ℕ) (D : Roster) : serves n k D ↔ Growth.serves n k D := by
  simp only [Growth.serves,Growth.legal,Growth.meaning,serves,valid,inside,value]

theorem break820 : ¬chain 820 := by
  rintro ⟨D,mono,opt⟩
  have upper (k : ℕ) : (D k).card ≤ Growth.price k := by
    rw [←Growth.length]
    exact (opt k).2 _ ((same_question ..).mpr (Growth.ok _))
  have covers (k : ℕ) := (same_question ..).mp (opt k).1
  exact Growth.no_inclusion (covers 3) (upper 3) (covers 4) (upper 4) (mono (by decide))

/-- First row, counted from 2, with no nested family of optimal prime rosters. -/
theorem first_break : IsLeast {n : ℕ | 2 ≤ n ∧ ¬chain n} 820 := by
  refine ⟨⟨by decide,break820⟩,?_⟩
  intro n h
  exact le_of_not_gt fun lt => h.2 (before820 h.1 lt)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem final_pool : reduction 820 Growth.twelve := by
  let ps : List ℕ := [2,3,5,7,13,19,41,43,163,271,409,811]
  rw [show Growth.twelve = ps.toFinset by unfold ps;decide +kernel]
  exact domination le_rfl (by unfold ps;decide +kernel)

/-- Even a single fixed, price-preserving reduction can hide half the
optimal choices. This does not affect the existence of a nested chain. -/
theorem four_become_two :
    (∀ k b, (∃ D : Roster, serves 820 k D ∧ D.card ≤ b) ↔
      ∃ D ⊆ Growth.twelve, serves 820 k D ∧ D.card ≤ b) ∧
    Growth.sixChoices.card = 4 ∧
    (Growth.sixChoices.filter (· ⊆ Growth.twelve)) =
      {insert 271 Growth.core,insert 811 Growth.core} ∧
    (Growth.sixChoices.filter (· ⊆ Growth.twelve)).card = 2 :=
  ⟨price_iff final_pool,by decide +kernel⟩

theorem by_marks {n p q : ℕ} (small : n ≤ 820) (pp : p.Prime) (pq : q.Prime)
    (valid : (marked n p &&& marked n q) = marked n q) : wider n p q := by
  refine ⟨pq,fun i _ d => ?_⟩
  by_contra fail
  have h := congrArg (fun x => Nat.testBit x i) valid
  simp only [Nat.testBit_and,(marked_iff small pq i).mpr fail,Bool.and_true] at h
  exact (marked_iff small pp i).mp h d

/-- Both retained alternatives can replace 269. Only one can replace
809. Column 271 separates the other pair. -/
theorem replacements :
    wider 820 269 271 ∧ wider 820 269 811 ∧
    wider 820 809 811 ∧ ¬wider 820 809 271 := by
  have p269 := ((prime_mem 269).mp (by decide +kernel)).1
  have p271 := ((prime_mem 271).mp (by decide +kernel)).1
  have p809 := ((prime_mem 809).mp (by decide +kernel)).1
  have p811 := ((prime_mem 811).mp (by decide +kernel)).1
  refine ⟨by_marks le_rfl p269 p271 (by decide +kernel),
    by_marks le_rfl p269 p811 (by decide +kernel),
    by_marks le_rfl p809 p811 (by decide +kernel),?_⟩
  intro h
  have miss := (marked_iff le_rfl p271 271 (n:=820)).mp (by decide +kernel)
  apply miss
  exact h.2 271 (by unfold inside;decide) (by
    by_contra gap
    exact (by decide +kernel : (marked 820 809).testBit 271 ≠ true)
      ((marked_iff le_rfl p809 _).mpr gap))

#print axioms recovery
#print axioms replacements
#print axioms first_break
#print axioms four_become_two

end PrimeWorkshop.Frontier

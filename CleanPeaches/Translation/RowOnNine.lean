module

public import CleanPeaches.Translation.Receipts
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section

namespace CleanPeaches.CorpusReceipt.RowOnNine

/-- An integer row whose target can be changed while its reading stays fixed. -/
def row (p : ℤ × ℤ) : ℤ := 3*p.1 - p.2

/-- Over the full integer board, the row preserves divisibility of the second coordinate by 3. -/
theorem divisible_three_iff (x y : ℤ) : 3 ∣ row (x,y) ↔ 3 ∣ y := by
  change 3 ∣ 3*x-y ↔ 3 ∣ y
  omega

/-- On the full board each integer x occurs on the fibre at nine. -/
theorem same_reading (x : ℤ) : row (x,3*x-9) = 9 := by simp [row]

/-- The row alone fails to identify the original pair, witnessed by two concrete ancestors. -/
theorem distinct_pairs : row (10,21) = 9 ∧ row (11,24) = 9 ∧
    ((10,21) : ℤ × ℤ) ≠ (11,24) := by decide

/-- The finite board for the receipt count is exactly these three states. -/
def state : Fin 3 → ℤ × ℤ := ![(9,18),(10,21),(11,24)]
def readRow (i : Fin 3) := row (state i)
def isDivisible (i : Fin 3) : Bool := decide (3 ∣ (state i).2)
def isEvenFirst (i : Fin 3) : Bool := decide (2 ∣ (state i).1)

theorem read_nine (i : Fin 3) : readRow i = 9 := by fin_cases i <;> decide

private theorem cases_three (P : Fin 3 → Prop) :
    (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

private theorem answers_nine {Z : Type*} (g : Fin 3 → Z) [DecidableEq Z] :
    answers readRow g 9 = {g 0, g 1, g 2} := by
  ext z
  rw [mem_answers, cases_three]
  simp [read_nine, eq_comm]

private theorem max_nine {Z : Type*} (g : Fin 3 → Z) :
    maxAnswers readRow g = (answers readRow g 9).card := by
  unfold maxAnswers
  simp_rw [read_nine]
  exact Finset.sup_const Finset.univ_nonempty _

/-- On the same retained row, the three receiver questions need one, two and three labels. -/
theorem answer_counts :
    maxAnswers readRow isDivisible = 1 ∧ maxAnswers readRow isEvenFirst = 2 ∧
      maxAnswers readRow state = 3 := by
  simp only [max_nine, answers_nine]
  decide

/-- The smallest fixed-width binary receipts cost zero, one and two bits respectively. -/
theorem bit_costs :
    Nat.clog 2 (maxAnswers readRow isDivisible) = 0 ∧
    Nat.clog 2 (maxAnswers readRow isEvenFirst) = 1 ∧
    Nat.clog 2 (maxAnswers readRow state) = 2 := by
  rw [answer_counts.1, answer_counts.2.1, answer_counts.2.2]
  decide

end CleanPeaches.CorpusReceipt.RowOnNine

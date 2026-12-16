import Before
import Counters

namespace PrimeWorkshop.Growth

def price : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 9
  | 5 => 11
  | _+6 => 12

/-- One minimum at each budget separately. -/
def best : ℕ → Finset ℕ
  | 0 => start 0
  | 1 => start 1
  | 2 => start 2
  | 3 => insert 271 core
  | 4 => nine
  | 5 => eleven
  | _+6 => twelve

theorem ok (k : ℕ) : serves 820 k (best k) := by
  match k with
  | 0 => exact start_zero
  | 1 => exact start_one
  | 2 => exact start_two
  | 3 => exact upper_three 271 (by decide +kernel)
  | 4 => exact upper_four
  | 5 => exact upper_five
  | _+6 => exact always _

theorem length (k : ℕ) : (best k).card = price k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide +kernel
  | _+6 => change twelve.card=12;decide +kernel

theorem minimum {k : ℕ} {D : Finset ℕ} (h : serves 820 k D) : price k ≤ D.card := by
  match k with
  | 0 => exact floor_zero h
  | 1 => exact floor_one h
  | 2 => exact floor_two h
  | 3 => exact lower_three h
  | 4 => exact lower_four h
  | 5 => rw [←length];exact Finset.card_le_card (five h)
  | _+6 => rw [←length];exact Finset.card_le_card (six (by omega) h)

theorem exact_price (k b : ℕ) :
    (∃ D : Finset ℕ, serves 820 k D ∧ D.card ≤ b) ↔ price k ≤ b := by
  constructor
  · rintro ⟨_,h,cap⟩
    exact (minimum h).trans cap
  exact fun le => ⟨best k,ok k,(length k).le.trans le⟩

theorem fixed_five {D : Finset ℕ} (ok : serves 820 5 D) (low : D.card = 11) :
    D = eleven :=
  (Finset.eq_of_subset_of_card_le (five ok) (by rw [low];decide +kernel)).symm

theorem fixed_later {D : Finset ℕ} {k : ℕ} (late : 6 ≤ k)
    (ok : serves 820 k D) (low : D.card = 12) : D = twelve :=
  (Finset.eq_of_subset_of_card_le (six late ok) (by rw [low];decide +kernel)).symm

def run (D : ℕ → Finset ℕ) := Monotone D ∧ ∀ k, serves 820 k (D k)

/-- A failure of nesting with perfect knowledge of every later question. -/
theorem unavoidable {D : ℕ → Finset ℕ} (h : run D) : 7 ≤ (D 3).card ∨ 10 ≤ (D 4).card := by
  by_contra! bad
  exact no_inclusion (h.2 3) (by omega) (h.2 4) (by omega) (h.1 (by decide))

theorem impossible : ¬ ∃ D, run D ∧ ∀ k, (D k).card = price k := by
  rintro ⟨D,h,all⟩
  have cost := unavoidable h
  rw [all,all] at cost
  exact (by decide : ¬(7 ≤ price 3 ∨ 10 ≤ price 4)) cost

/-- A shortest three-column list that fits a shortest five-column
list is already uniquely determined. The intervening step must cost extra. -/
theorem return271 {D : ℕ → Finset ℕ} (h : run D)
    (low : (D 3).card = 6) (back : (D 5).card = 11) : D 3 = insert 271 core := by
  have sub := h.1 (by decide : 3 ≤ 5)
  rw [fixed_five (h.2 5) back] at sub
  have only : ∀ E ∈ sixChoices, E ⊆ eleven → E = insert 271 core := by decide +kernel
  exact only _ ((three low.le).mp (h.2 3)) sub

#print axioms exact_price
#print axioms impossible
#print axioms return271

end PrimeWorkshop.Growth

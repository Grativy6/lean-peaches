import FirstSteps

/-! One nested sequence of optimal prime lists, for every budget of
inside columns in Pascal row 210. -/

namespace PrimeWorkshop.Horizon

def size : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 6
  | 4 => 10
  | 5 => 12
  | _+6 => 13

def chosen : ℕ → Finset ℕ
  | 0 => {2}
  | 1 => {2,7}
  | 2 => {2,7,19}
  | 3 => six
  | 4 => insert 41 FourColumns.need
  | 5 => FiveColumns.needed ∪ FiveColumns.u
  | _+6 => thirteen

theorem correct (n : ℕ) : serves n (chosen n) := by
  match n with
  | 0 => exact low_checks.1
  | 1 => exact low_checks.2.1
  | 2 => exact low_checks.2.2.1
  | 3 => exact low_checks.2.2.2
  | 4 => exact (FourColumns.costs 41 (by decide)).1
  | 5 => exact (FiveColumns.small FiveColumns.u (by decide)).1
  | k+6 => exact always (k+6)

theorem card (n : ℕ) : (chosen n).card = size n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide +kernel
  | k+6 => change thirteen.card = 13; decide +kernel

theorem grew : Monotone chosen := by
  apply monotone_nat_of_le_succ
  intro n
  show chosen n ⊆ chosen (n+1)
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide +kernel
  | k+6 => exact Finset.Subset.refl _

theorem least (n : ℕ) (D : Finset ℕ) (test : serves n D) : size n ≤ D.card := by
  match n with
  | 0 => exact zero_floor test
  | 1 => exact one_floor test
  | 2 => exact two_floor test
  | 3 => exact (three_floor test).1
  | 4 => exact (FourColumns.minimum (D:=D) test).1
  | 5 => exact (FiveColumns.minimum5 (D:=D) test).1
  | k+6 =>
    rw [←card]
    exact Finset.card_le_card (unique_tail (by omega : 6 ≤ k+6) test)

/-- A list of at most b prime labels suffices exactly at the displayed threshold. -/
theorem exact_price (n b : ℕ) :
    (∃ D : Finset ℕ, serves n D ∧ D.card ≤ b) ↔ size n ≤ b := by
  constructor
  · rintro ⟨D,ok,small⟩
    exact (least n D ok).trans small
  exact fun le => ⟨chosen n,correct n,by rwa [card]⟩

/-- At four columns, keeping the previous optimum eliminates six of seven choices. -/
theorem next_unique (old current : Finset ℕ)
    (ok : serves 3 old) (min3 : old.card = 6)
    (next : serves 4 current) (min4 : current.card = 10) :
    old ⊆ current ↔ current = chosen 4 := by
  have e : old = chosen 3 := (three_floor ok).2 min3
  constructor
  · intro grow
    have mem : 41 ∈ old := by rw [e];decide
    exact (FourColumns.keep41 current next min4).mp (grow mem)
  intro eq
  rw [e,eq]
  exact grew (by decide : 3 ≤ 4)

end PrimeWorkshop.Horizon

import Need1211
import Enough1211
import Price1274

/-! Every pair of budgets can share exact prices, but no plan is cheapest
at 2, 3 and 4 together. The same prices on another row cost two extras. -/
namespace PrimeWorkshop.Pairing
open Finset
open Growth (serves legal)

def price : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 15
  | _+7 => 16

def good (D : ℕ → Roster) := Monotone D ∧ ∀ k, serves 1211 k (D k)
def exactAt (D : ℕ → Roster) (k : ℕ) := (D k).card = price k

theorem minimum (k : ℕ) {D : Roster} (ok : serves 1211 k D) : price k ≤ D.card := by
  match k with
  | 0 =>
    obtain ⟨p,hp,_⟩ := ok [] (by unfold legal;decide) (by decide +kernel)
    exact card_pos.mpr ⟨p,hp⟩
  | 1 =>
    have h : missing 1 ∅ [[1],[519],[525]] := by unfold missing legal; decide +kernel
    exact two ok (empty_subset _) h (by decide +kernel)
  | 2 => exact floor2 ok
  | 3 => exact floor3 ok
  | 4 => exact floor4 ok
  | 5 => exact floor5 ok
  | 6 => exact floor6 ok
  | k+7 =>
    apply floor7
    exact fun I h => ok I ⟨h.1.trans (by omega),h.2⟩

theorem impossible {D : ℕ → Roster} (h : good D) (two : exactAt D 2)
    (three : exactAt D 3) (four : exactAt D 4) : False := by
  have m := at_two (h.2 2) two
  have x := at_three (h.2 3) three (h.1 (by decide : 2 ≤ 3) m)
  have b := at_four (h.2 4) (h.1 (by decide : 2 ≤ 4) m) (h.1 (by decide : 3 ≤ 4) x)
  change (D 4).card=8 at four
  omega

inductive Pay | at2 | at3 | at4
def stage : Pay → ℕ
  | .at2 => 2
  | .at3 => 3
  | .at4 => 4

def plan (j : Pay) : ℕ → Roster
  | 0 => {7}
  | 1 => {7,173}
  | 2 => match j with
    | .at2 => a2
    | _ => b2
  | 3 => match j with
    | .at2 => a3
    | .at3 => c3
    | .at4 => b3
  | 4 => match j with
    | .at2 => a4
    | .at3 => b4
    | .at4 => c4
  | 5 => match j with
    | .at4 => b5
    | _ => a5
  | 6 => a6
  | _+7 => completeList

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem low0 : serves 1211 0 {7} := by
  rw [show ({7} : Roster) = [7].toFinset by decide]
  exact Growth.works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem low1 : serves 1211 1 {7,173} := by
  rw [show ({7,173} : Roster) = [173,7].toFinset by decide]
  exact Growth.works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem low2a : serves 1211 2 a2 := by
  rw [show a2 = [173,11,7,5].toFinset by decide]
  exact Growth.works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem low2b : serves 1211 2 b2 := by
  rw [show b2 = [173,241,7].toFinset by decide]
  exact Growth.works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem valid (j : Pay) : good (plan j) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases j <;> decide +kernel
    | _+7 => exact Subset.refl _
  intro k
  match k with
  | 0 => exact low0
  | 1 => exact low1
  | 2 => cases j <;> first | exact low2a | exact low2b
  | 3 => cases j <;> first | exact hit_a3 | exact hit_b3 | exact hit_c3
  | 4 => cases j <;> first | exact hit_a4 | exact hit_b4 | exact hit_c4
  | 5 => cases j <;> first | exact hit_a5 | exact hit_b5
  | 6 => exact hit_a6
  | k+7 => exact all (k+7)

theorem size (j : Pay) (k : ℕ) :
    (plan j k).card = price k + if k=stage j then 1 else 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases j <;> decide +kernel
  | k+7 =>
    have no : k+7 ≠ stage j := by cases j <;> simp [stage]
    rw [ite_eq_right no,Nat.add_zero]
    change completeList.card = 16
    decide +kernel

theorem any_two (i k : ℕ) :
    ∃ D, good D ∧ exactAt D i ∧ exactAt D k := by
  have choose : ∃ j, i ≠ stage j ∧ k ≠ stage j := by
    by_cases a : i ≠ 2 ∧ k ≠ 2
    · exact ⟨.at2,a⟩
    by_cases b : i ≠ 3 ∧ k ≠ 3
    · exact ⟨.at3,b⟩
    exact ⟨.at4,show i ≠ 4 by omega,show k ≠ 4 by omega⟩
  obtain ⟨j,left,right⟩ := choose
  exact ⟨plan j,valid j,by simp [exactAt,size,left],by simp [exactAt,size,right]⟩

theorem exact_price (k b : ℕ) :
    (∃ D : Roster, serves 1211 k D ∧ D.card ≤ b) ↔ price k ≤ b := by
  refine ⟨fun ⟨D,h,small⟩ => (minimum k h).trans small,?_⟩
  obtain ⟨D,h,same,_⟩ := any_two k k
  exact fun le => ⟨D k,h.2 k,same.le.trans le⟩

theorem equal_tables (k : ℕ) (le : k ≤ 6) : price k = Second.price k := by
  interval_cases k <;> rfl

#print axioms impossible
#print axioms valid
#print axioms size
#print axioms any_two
#print axioms exact_price
#print axioms equal_tables

end PrimeWorkshop.Pairing

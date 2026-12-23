import FlowTotal
import HeightTower

noncomputable section
namespace Stripes.Flow
open Density Frequency Phase Window.Settling Finset
open scoped Classical

variable {k t p q d a : ℕ}

def outstanding (k t d : ℕ) := level d (fun a => symbol k a d-t)
def overLevel (k t d : ℕ) := level d (fun a => excessLoss k t a d)

theorem pay_level (k : ℕ) (start : 4 ≤ d) (positive : 1 ≤ t) :
    overLevel k t d+outstanding k t (d+1) ≤
      outstanding k t d+(current k 0 t d).card := by
  have eq := sum_le_sum (s:=range (2^d)) (fun i hi => pay k (mem_range.mp hi) start positive)
  simp only [sum_add_distrib] at eq
  rw [outstanding,level_step,outstanding,current,card_filter,overLevel]
  simp only [level,sum_add_distrib]
  omega

/-- For t=3, the left side charges a three-place loss once,
    a four-place loss twice, and so on. -/
theorem paid_interval (k : ℕ) (old : 4 ≤ p) (later : p ≤ q) (positive : 1 ≤ t) :
    (∑ d ∈ Ico p q, overLevel k t d) + outstanding k t q ≤
      outstanding k t p + (events k 0 t p q).card := by
  induction q,later using Nat.le_induction with
  | base => simp [events_start]
  | succ d ge ih =>
    rw [Finset.sum_Ico_succ_top ge,events_step k 0 positive old ge]
    have := pay_level k (old.trans ge) positive
    omega

theorem all_odd_cost (check : LocalChecks k) (late : 4 ≤ q) :
    (∑ d ∈ Ico 4 q, overLevel k 3 d) ≤ (events k 0 3 4 q).card := by
  have bill := paid_interval k le_rfl late (by decide : 1 ≤ 3)
  have empty : outstanding k 3 4=0 := by
    unfold outstanding level
    apply sum_eq_zero
    intro i hi
    have small := (evidence check).ceiling (mem_range.mp hi) (Or.inr (by decide))
    exact Nat.sub_eq_zero_of_le small
  rw [empty,zero_add] at bill
  exact le_trans (Nat.le_add_right _ _) bill

theorem full_scope (prev : Ceiling k t p) (old : 4 ≤ p) (large : 3 ≤ t)
    (small : k < 2^p) (lo : a < 2^d) (after : 4 ≤ d) :
    loss (cleared k) a d ≤ t :=
  local_ceiling prev old large lo after (Or.inl small)

theorem all_depths_eight (small : k < 2^63) (lo : a < 2^d) :
    loss (cleared k) a d ≤ 8 := by
  by_cases early : d < 4
  · exact any_allowance k lo (by omega)
  exact full_scope (at_sixtythree k) (by decide) (by decide) small lo (by omega)

/-- Keep the exponent symbolic. No need to construct a binary word
    with more than a sextillion digits. -/
theorem at_most_three (check : LocalChecks k) (lo : a < 2^d)
    (next : k < 2^1574122160956548404565 ∨ 4*(d+1) < 2^1574122160956548404565) :
    loss (cleared k) a d ≤ 3 := by
  by_cases early : d < 4
  · have := forbidden check lo (by omega)
    omega
  exact local_ceiling (triple_ceiling check) (by decide) (by decide) lo (by omega) next

end Stripes.Flow

import LaneEntry
import LanePoint0
import LanePoint1
import LanePoint5
import LaneSound

noncomputable section
namespace Stripes.Lanes
open Density Window.Settling Window.Roots

variable {k s : ℕ}

/-- The initial split loses two on three quarters of the entry word.
    On the remaining quarter it passes the pair onward. -/
theorem initial_loss (entry : k%2^136=principal) :
    loss (cleared k) 258 138=if k%2^138=atBit 1 then 0 else 2 := by
  have low : atBit 1%2^136=principal := by decide
  have even : k%2=0 := by unfold principal at entry;omega
  have localCost := (rule258 even).2.2 138 (by decide)
  rw [show 138-2=136 by rfl,low,entry] at localCost
  rw [localCost];split_ifs <;> simp_all

/-- Count only this particular pair, stopping if it disappears on
    the first split. No other loss is charged to the test. -/
def fee (k : ℕ) :=
  loss (cleared k) 258 138 +
    if k%2^138=atBit 1 then loss (cleared k) far 139 else 0

theorem seven_of_eight (entry : k%2^136=principal) :
    fee k=if k%2^139=atBit 5 then 0 else 2 := by
  rw [fee,initial_loss entry]
  by_cases side : k%2^138=atBit 1
  · rw [ite_eq_left side,ite_eq_left side,zero_add,after_price side]
  have skip : k%2^139≠atBit 5 := by
    intro eq
    apply side
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (by decide : 138≤139)),eq];decide
  rw [ite_eq_right side,ite_eq_right side,ite_eq_right skip]

theorem charged (paid : fee k=2) : (places k).card+2 ≤ k := by
  rw [fee] at paid
  by_cases side : k%2^138=atBit 1
  · have entry : k%2^136=principal := by
      rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (by decide : 136≤138)),side];decide
    rw [initial_loss entry,ite_eq_left side,ite_eq_left side,zero_add] at paid
    exact Run.local_cost (by decide : far < 2^139) paid
  rw [ite_eq_right side,add_zero] at paid
  exact Run.local_cost (by decide : 258 < 2^138) paid

theorem lose (entry : k%2^136=principal) (avoid : k%2^139≠atBit 5) :
    (places k).card+2 ≤ k :=
  charged ((seven_of_eight entry).trans (ite_eq_right avoid))

theorem exact_zero : (places (atBit 0)).card+2=atBit 0 :=
  le_antisymm (lose (by decide) (by decide)) (lower verified0)

theorem exact_one : (places (atBit 1)).card+2=atBit 1 :=
  le_antisymm (lose (by decide) (by decide)) (lower verified1)

theorem exact_five : (places (atBit 5)).card=atBit 5 := full verified5

theorem last_bit_matters :
    atBit 5=atBit 1+2^138 ∧ atBit 1%2^138=atBit 5%2^138 ∧
    fee (atBit 1)=2 ∧ fee (atBit 5)=0 ∧
    (places (atBit 1)).card+2=atBit 1 ∧ (places (atBit 5)).card=atBit 5 :=
  ⟨by decide,by decide,by rw [seven_of_eight (by decide)];decide,
    by rw [seven_of_eight (by decide)];decide,exact_one,exact_five⟩

end Stripes.Lanes

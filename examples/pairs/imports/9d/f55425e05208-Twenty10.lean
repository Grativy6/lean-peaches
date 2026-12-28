import Score10

namespace Window.Digit
open Finset Seven BinarySlices.Ticket

-- Digits in adjacent pairs have equal charges. The only weights used
-- are 0,1,7,3,9. No word length or design is supplied to this table.
def price : Weights
  | 2 | 3 => 1
  | 4 | 5 => 7
  | 6 | 7 => 3
  | 8 | 9 => 9
  | _ => 0

def records (q : ℕ) (w : Weights) (h : ℕ) (i : Model) :=
  (List.range 10).map (fun z => (amount w h i + w z)%q)

def good (h : ℕ) := ∀ (i j : Model) (x y : Fin 10),
  (amount price h i + price x.val)%20 =
  (amount price h j + price y.val)%20 → i=j

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem all_good : good 2 ∧ good 4 ∧ good 8 ∧ good 6 := by
  unfold good
  decide +kernel

theorem safe_twenty : safe 20 price := by
  intro h p i j x y l r
  have g : good h := by
    rcases p with rfl|rfl|rfl|rfl
    · exact all_good.1
    · exact all_good.2.1
    · exact all_good.2.2.1
    · exact all_good.2.2.2
  exact g i j ⟨x,l⟩ ⟨y,r⟩

theorem works : distinct 20 price := (reduction _ _).mpr safe_twenty

theorem photo : trit 16 0=1 ∧ trit 16 1=2 ∧ trit 16 2=0 := by
  decide +kernel

theorem collision :
    present 16 0 0 ∧ present 16 1 1 ∧ present 16 2 3 ∧
    after ink 16 0 0%3=1 ∧ after ink 16 1 1%3=1 ∧ after ink 16 2 3%3=1 := by
  unfold present
  decide +kernel

theorem old_fails : ¬distinct 3 ink := by
  intro h
  obtain ⟨a,b,_,u,v,_⟩ := collision
  exact (by decide : (0:Model)≠1) (h 4 (by decide) 0 1 0 1 a b (u.trans v.symm))

-- With no deletion the score is unchanged by losing the empty subset.
theorem complete (k : ℕ) (p : 1≤k) : Function.Injective (fun i => total price (2^k) i%20) := by
  have keep (i : Model) : present (2^k) i 0 := by
    have := bounds (lower p) i
    rw [present,Seven.present];omega
  have eq (i : Model) : after price (2^k) i 0=total price (2^k) i := by
    have t := (row _ i).sum_erase_add (fun u=>price (u%10)) (keep i)
    exact t
  intro i j e
  exact works k p i j 0 0 (keep i) (keep j) (by rwa [eq,eq])
end Window.Digit

import Hints10
import Gap10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

def clean (q : ℕ) (w : Weights) (m : ℕ) :=
  ∀ i j, total w m i%q=total w m j%q → i=j

theorem clean_floor {q : ℕ} (w : Weights) (m : ℕ) (p : 0<q) (h : clean q w m) : 3≤q := by
  have l (i : Model) := Nat.mod_lt (total w m i) p
  have d (i j : Model) (ne : i≠j) : total w m i%q ≠ total w m j%q :=
    fun e => ne (h _ _ e)
  have a := l 0
  have b := l 1
  have c := l 2
  have x := d 0 1 (by decide)
  have y := d 0 2 (by decide)
  have z := d 1 2 (by decide)
  omega

def adjacentMaker (i : ℕ) := if i=1 then nearPair else permute (permute nearPair)
def isolated (i : ℕ) := if i=0 then three else permute three

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem pair_plan : plan 12 bestBit adjacentMaker := by
  apply enough
  intro h ph
  rcases ph with rfl|rfl|rfl|rfl <;> exact ⟨rfl,run_small (by unfold small_test;decide +kernel)⟩

theorem three_plan : plan 19 lonely isolated := by
  apply enough
  intro h ph
  rcases ph with rfl|rfl|rfl|rfl <;> exact ⟨rfl,run_small (by unfold small_test;decide +kernel)⟩

def displayed (a b c d : ℕ) :=
  if decide (a=b) && decide (b=c) && decide (c=d) then 20
  else if decide (a=c) && decide (b=d) then 15
  else if (decide (a=b) && decide (c=d)) || (decide (a=d) && decide (b=c)) then 12 else 19

theorem diagram (a b c d : ℕ) : tier a b c d=displayed a b c d := by
  simp only [tier,displayed,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,and_assoc]

def table (f : Weights) := (List.range 10).map f

theorem examples : table price=[0,0,1,1,7,7,3,3,9,9] ∧
    table (adjacentMaker 1)=[0,0,1,1,3,3,0,1,10,10] ∧
    table (adjacentMaker 0)=[0,0,10,10,0,1,3,3,1,1] := by decide +kernel

end Window.Digit

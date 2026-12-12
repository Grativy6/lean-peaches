/-!
# Three pairs, one reading

Run `lean --run examples/ReadingNine.lean` with Lean 4 alone.
Both people know this board and the row. Only the answer 9 travels.
Each bit count prices one question, with a new choice of code each time.

This file counts the distinct answers on the displayed board.
CleanPeaches/Translation/Receipts.lean proves the general minimum.
CleanPeaches/Translation/RowOnNine.lean specializes it to these three pairs.
-/
namespace ReadingNine

abbrev Pair := Int × Int
def board : List Pair := [(9,18),(10,21),(11,24)]
def row (p : Pair) : Int := 3*p.1 - p.2
def divisible (p : Pair) : Bool := p.2 % 3 == 0
def even (p : Pair) : Bool := p.1 % 2 == 0

/-- Answer count at a particular reading. The empty case has no price. -/
def answers {α : Type} [BEq α] (r : Int) (ask : Pair → α) : List α :=
  ((board.filter (fun p => row p == r)).map ask).eraseDups

def price (count : Nat) : Option Nat :=
  if count == 0 then none
  else if count == 1 then some 0
  else some ((count-1).log2+1)

def costs (r : Int) :=
  [price (answers r divisible).length, price (answers r even).length,
   price (answers r id).length]

theorem three : board.map row = [9,9,9] ∧
    answers 9 divisible = [true] ∧ (answers 9 even).length = 2 ∧
    (answers 9 id).length = 3 := by decide +kernel

theorem prices : costs 9 = [some 0, some 1, some 2] ∧
    costs 8 = [none,none,none] := by decide +kernel

end ReadingNine

open ReadingNine
def main : IO Unit := do
  IO.println s!"Pairs       {board}"
  IO.println s!"Readings    {board.map row}"
  for (question, cost) in ["Is y divisible by three?", "Is x even?", "Which pair was used?"].zip (costs 9) do
    match cost with
    | some n => IO.println s!"{n} extra {if n == 1 then "bit " else "bits"}    {question}"
    | none => IO.println s!"No matching pair    {question}"

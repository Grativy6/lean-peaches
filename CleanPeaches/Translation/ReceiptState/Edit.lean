module

public import CleanPeaches.Translation.ReceiptState.Packet
public import CleanPeaches.Translation.ReceiptState.RowReadingEdit

@[expose] public section

/-! The receiver chooses the operation and the signed amount. Every possible starting
reading is interpreted separately and its answer to x-even is carried through the edit. -/

open Lean

namespace ReceiptLab

structure Worked where
  source_reading : String
  old_r : String
  new_r : String
  x_even_answer : String
  deriving FromJson, DecidableEq, Repr, ToExpr

structure EditReply where
  rule : String
  x : String
  operation : String
  amount : String
  delta_y : String
  delta_r : String
  source_state : Reply
  possibilities_after_edit : Array Worked
  new_reading_status : String
  x_even_status : String
  newReading : TextField
  xEvenAnswer : TextField
  deriving ToExpr

instance : FromJson EditReply where
  fromJson? j := return {
    rule := ← j.getObjValAs? _ "rule"
    x := ← j.getObjValAs? _ "x"
    operation := ← j.getObjValAs? _ "operation"
    amount := ← j.getObjValAs? _ "amount"
    delta_y := ← j.getObjValAs? _ "delta_y"
    delta_r := ← j.getObjValAs? _ "delta_r"
    source_state := ← j.getObjValAs? _ "source_state"
    possibilities_after_edit := ← j.getObjValAs? _ "possibilities_after_edit"
    new_reading_status := ← j.getObjValAs? _ "new_reading_status"
    x_even_status := ← j.getObjValAs? _ "x_even_status"
    newReading := ← readField j "new_reading"
    xEvenAnswer := ← readField j "x_even_answer"
  }

def digits? : List Char → Option Nat
  | [] => none
  | c :: cs => do
    guard c.isDigit
    guard (cs.all fun a ↦ a.isDigit || a == '_')
    return cs.foldl (fun n a ↦ if a == '_' then n else 10 * n + (a.toNat - '0'.toNat))
      (c.toNat - '0'.toNat)

/-- The pinned Rust num-bigint parser accepts an optional sign, an ASCII digit, and
further ASCII digits or underscores. The source spelling stays in the worked result. -/
def decimal? (s : String) : Option Int :=
  match s.toList with
  | '+' :: cs => (digits? cs).map Int.ofNat
  | '-' :: cs => (digits? cs).map Int.negOfNat
  | cs => (digits? cs).map Int.ofNat

def change? (verb : String) (amount : Int) : Option Int :=
  if verb == "add-to-y" then some amount else if verb == "subtract-from-y" then some (-amount) else none

def changedReading (old change : Int) := old - change

theorem changedReading_on_row (x y change : Int) :
    changedReading (CleanPeaches.CorpusReceipt.RowOnNine.row (x,y)) change =
      CleanPeaches.CorpusReceipt.RowOnNine.row (x,y+change) :=
  (CleanPeaches.Quality.RowReadingEdit.recalculate x y change).symm

def changeOne? (delta : Int) (pair : Alternative) : Option Worked := do
  let old ← decimal? pair.reading
  return ⟨pair.reading, toString old, toString (changedReading old delta), pair.answer⟩

def editBody (p : Packet) (r : EditReply) (name verb : String) (amount delta : Int) : Prop :=
  let newR := uniform (r.possibilities_after_edit.toList.map Worked.new_r)
  Exact p r.source_state "x-even" name ∧
  r.rule = "R = 3x - y" ∧ r.x = "fixed" ∧ r.operation = verb ∧ r.amount = toString amount ∧
  r.delta_y = toString delta ∧ r.delta_r = toString (-delta) ∧
  r.source_state.possibilities.toList.mapM (changeOne? delta) = some r.possibilities_after_edit.toList ∧
  r.newReading = TextField.result newR ∧ r.xEvenAnswer = r.source_state.answer ∧
  r.new_reading_status = (if newR.isSome then "resolved" else "unresolved") ∧
  r.x_even_status = r.source_state.answerStatus

instance (p : Packet) (r : EditReply) (name verb : String) (amount delta : Int) :
    Decidable (editBody p r name verb amount delta) := by unfold editBody; infer_instance

/-- The signed operation and amount are inputs from the caller, independent of the reply. -/
def ExactEdit (p : Packet) (r : EditReply) (name verb amountText : String) : Prop :=
  match decimal? amountText with
  | none => False
  | some amount =>
    match change? verb amount with
    | none => False
    | some delta => editBody p r name verb amount delta

instance (p : Packet) (r : EditReply) (name verb amountText : String) :
    Decidable (ExactEdit p r name verb amountText) := by
  unfold ExactEdit
  split
  · infer_instance
  · split <;> infer_instance

end ReceiptLab

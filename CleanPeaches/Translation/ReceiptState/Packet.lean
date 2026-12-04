module

public import CleanPeaches.Translation.Receipts
public import Mathlib.Data.Fintype.Pi
public import Lean.Data.Json
public import Lean.ToExpr
public meta import Lean.Elab.Term
import Mathlib.Tactic

@[expose] public section

/-! A receipt checker's independent specification. A completion assigns a reachable row
to each named state, respects its disclosed reading and witnesses every advertised cell. -/

open Lean

namespace ReceiptLab

inductive TextField where
  | omitted
  | null
  | text (word : String)
  deriving DecidableEq, Repr, ToExpr

def TextField.inputName : TextField → String
  | .omitted => "omitted"
  | .null => "null"
  | .text _ => "supplied"

def TextField.result (x : Option String) : TextField :=
  x.elim .omitted .text

def readField (j : Json) (key : String) : Except String TextField := do
  let members ← j.getObj?
  match members.get? key with
  | none => return .omitted
  | some .null => return .null
  | some value => return .text (← value.getStr?)

structure Row where
  reading : String
  answers_in_label_order : Array String
  deriving FromJson, ToExpr

structure Mark where
  state : String
  label : Nat
  reading : TextField
  deriving ToExpr

instance : FromJson Mark where
  fromJson? j := return ⟨← j.getObjValAs? _ "state", ← j.getObjValAs? _ "label", ← readField j "reading"⟩

structure Packet where
  question : String
  states : Nat
  reachable_readings : Nat
  labels_needed : Nat
  fixed_width_bits : Nat
  decoder : Array Row
  receipts : Array Mark
  coverage : TextField := .omitted
  deriving ToExpr

instance : FromJson Packet where
  fromJson? j := return {
    question := ← j.getObjValAs? _ "question"
    states := ← j.getObjValAs? _ "states"
    reachable_readings := ← j.getObjValAs? _ "reachable_readings"
    labels_needed := ← j.getObjValAs? _ "labels_needed"
    fixed_width_bits := ← j.getObjValAs? _ "fixed_width_bits"
    decoder := ← j.getObjValAs? _ "decoder"
    receipts := ← j.getObjValAs? _ "receipts"
    coverage := ← readField j "coverage"
  }

structure Alternative where
  reading : String
  answer : String
  deriving FromJson, DecidableEq, Repr, ToExpr

structure Reply where
  question : String
  state : String
  label : Nat
  inputField : String
  readingStatus : String
  answerStatus : String
  reading : TextField
  answer : TextField
  possibilities : Array Alternative
  assumption : String
  deriving ToExpr

instance : FromJson Reply where
  fromJson? j := return {
    question := ← j.getObjValAs? _ "question"
    state := ← j.getObjValAs? _ "state"
    label := ← j.getObjValAs? _ "label"
    inputField := ← j.getObjValAs? _ "input_reading"
    readingStatus := ← j.getObjValAs? _ "reading_status"
    answerStatus := ← j.getObjValAs? _ "answer_status"
    reading := ← readField j "reading"
    answer := ← readField j "answer"
    possibilities := ← j.getObjValAs? _ "possibilities"
    assumption := ← j.getObjValAs? _ "assumption"
  }

abbrev State (p : Packet) := Fin p.receipts.size
abbrev Reading (p : Packet) := Fin p.decoder.size
abbrev Assignment (p : Packet) := State p → Reading p

def Agrees (field : TextField) (word : String) : Prop :=
  match field with
  | .text known => known = word
  | _ => True

instance (field : TextField) (word : String) : Decidable (Agrees field word) := by
  cases field <;> unfold Agrees <;> infer_instance

/-- The visible states respect their supplied readings and use reachable labels. -/
def Visible (p : Packet) (f : Assignment p) : Prop :=
  ∀ i : State p, Agrees p.receipts[i].reading p.decoder[f i].reading ∧
    p.receipts[i].label < p.decoder[f i].answers_in_label_order.size

instance (p : Packet) (f : Assignment p) : Decidable (Visible p f) := by
  unfold Visible
  infer_instance

/-- A complete roster itself witnesses every cell, including labels different from the query. -/
def Completes (p : Packet) (f : Assignment p) : Prop :=
  Visible p f ∧
  ∀ y : Reading p, ∀ k : Fin p.decoder[y].answers_in_label_order.size,
    ∃ i : State p, f i = y ∧ p.receipts[i].label = k.val

instance (p : Packet) (f : Assignment p) : Decidable (Completes p f) := by
  unfold Completes
  infer_instance

def Fits (p : Packet) (f : Assignment p) : Prop :=
  if p.coverage = .text "open-roster" then Visible p f else Completes p f

instance (p : Packet) (f : Assignment p) : Decidable (Fits p f) := by
  unfold Fits
  split <;> infer_instance

def scopeText (p : Packet) : String :=
  if p.coverage = .text "open-roster" then
    "All decoder rows are listed. Additional unlisted states may witness any cell."
  else "All named states are listed and every decoder cell has a witness."

def atState (p : Packet) (f : Assignment p) (i : State p) : Option Alternative := do
  let row := p.decoder[f i]
  return ⟨row.reading, ← row.answers_in_label_order[p.receipts[i].label]?⟩

def shape (p : Packet) : Prop :=
  (p.coverage = .omitted ∨ p.coverage = .text "complete" ∨ p.coverage = .text "open-roster") ∧
  p.states = p.receipts.size ∧ p.reachable_readings = p.decoder.size ∧
  (p.receipts.toList.map Mark.state).Nodup ∧ (p.decoder.toList.map Row.reading).Nodup ∧
  (∀ y : Reading p, 0 < p.decoder[y].answers_in_label_order.size ∧ p.decoder[y].answers_in_label_order.toList.Nodup) ∧
  p.labels_needed = p.decoder.foldl (fun n row ↦ max n row.answers_in_label_order.size) 0 ∧
  p.fixed_width_bits = Nat.clog 2 p.labels_needed

instance (p : Packet) : Decidable (shape p) := by
  unfold shape
  infer_instance

def uniform (values : List String) : Option String :=
  match values with
  | [] => none
  | x :: xs => if xs.all (· == x) then some x else none

def summaryAgrees (r : Reply) (field : TextField) : Prop :=
  let reading := uniform (r.possibilities.toList.map Alternative.reading)
  let answer := uniform (r.possibilities.toList.map Alternative.answer)
  r.inputField = field.inputName ∧ r.reading = TextField.result reading ∧
  r.answer = TextField.result answer ∧
  r.readingStatus = (if field.inputName == "supplied" then "supplied" else if reading.isSome then "forced" else "unresolved") ∧
  r.answerStatus = (if answer.isSome then "resolved" else "unresolved")

instance (r : Reply) (field : TextField) : Decidable (summaryAgrees r field) := by
  unfold summaryAgrees
  infer_instance

/-- Every listed alternative has a full source assignment and every compatible assignment
yields one listed alternative. Question and state are chosen by the receiving client. -/
def Exact (p : Packet) (r : Reply) (question name : String) : Prop :=
  shape p ∧ p.question = question ∧ r.question = question ∧ r.state = name ∧ r.assumption = scopeText p ∧
  0 < r.possibilities.size ∧ (r.possibilities.toList.map Alternative.reading).Nodup ∧
  ∃ i : State p, p.receipts[i].state = name ∧ r.label = p.receipts[i].label ∧ summaryAgrees r p.receipts[i].reading ∧
    (∀ a : Fin r.possibilities.size, ∃ f : Assignment p, Fits p f ∧ atState p f i = some r.possibilities[a]) ∧
    (∀ f : Assignment p, Fits p f → ∃ a : Fin r.possibilities.size, atState p f i = some r.possibilities[a])

instance (p : Packet) (r : Reply) (question name : String) : Decidable (Exact p r question name) := by
  unfold Exact
  infer_instance

end ReceiptLab

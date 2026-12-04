module

public import Lean.Data.Json

@[expose] public section
namespace CleanPeaches

/-- Named exact text fields are the common wire view. Each specimen gives them
a mathematical interpretation and proves that interpretation for its output. -/
abbrev TextFields := List (String × String)

inductive Datum where
  | integer (n : Int)
  | fraction (numerator denominator : Int)
  | answer (yes : Bool)
  | text (s : String)
  deriving DecidableEq, Repr

abbrev Fields := List (String × Datum)

def Datum.display : Datum → String
  | .integer n => toString n
  | .fraction n d => s!"{n}/{d}"
  | .answer yes => if yes then "yes" else "no"
  | .text s => s

structure Certificate where
  fields : Fields
  meaning : Fields → Prop
  earned : meaning fields

abbrev Inputs := List (String × Int)
abbrev Specimen := Inputs → Except String Certificate

def integerInput (inputs : Inputs) (name : String) : Except String Int :=
  ((inputs.find? (fun pair ↦ pair.1 == name)).map Prod.snd).elim
    (.error s!"Missing input {name}.") .ok

/-- A failed request has no successful mathematical observation. -/
def Establishes (instanceResult : Except String Certificate) (seen : Fields) : Prop :=
  match instanceResult with
  | .ok cert => cert.meaning seen
  | .error _ => False

theorem certifyFields (instanceResult : Except String Certificate) (seen : Fields)
    (matchFields : instanceResult.map Certificate.fields = .ok seen) :
    Establishes instanceResult seen := by
  cases instanceResult with
  | error _ => contradiction
  | ok cert =>
    change Except.ok cert.fields = (Except.ok seen : Except String Fields) at matchFields
    exact (Except.ok.inj matchFields) ▸ cert.earned

end CleanPeaches

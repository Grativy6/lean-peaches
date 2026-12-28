import TwoStreams
open Window.Settling
noncomputable section

namespace CubicMemory

def eqN (a b : Nat) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def steady (x : Nat → Nat) := Fixed 3 x
def coherentInput := Window.Settling.Stream
def matchesDigits := Same
def lead := signal
def reverseDigits := mirror

def ClassesLaw : Prop :=
allMap (fun s => implies (coherentInput s)
  (iffP (negP (steady s)) (either (matchesDigits s lead) (matchesDigits s reverseDigits))))

def WitnessLaw : Prop :=
both (both (coherentInput lead) (negP (steady lead)))
     (both (coherentInput reverseDigits) (negP (steady reverseDigits)))

def SplitLaw : Prop :=
both (eqN (lead 2) 2) (eqN (reverseDigits 2) 0)

theorem classes_law : ClassesLaw := by
  intro s ok
  exact Window.Settling.two_only s ok

theorem witness_law : WitnessLaw := by
  exact ⟨⟨Window.Settling.coherent,Window.Settling.never⟩,
    Window.Settling.mirror_stream,Window.Settling.mirror_never⟩

theorem split_law : SplitLaw := by
  exact Window.Settling.separation

end CubicMemory

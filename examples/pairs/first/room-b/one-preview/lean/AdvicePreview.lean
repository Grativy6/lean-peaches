import Advice
open Stride

namespace AdvicePreview

def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def tracks (p : List Bool → Prop) := ∀ l, p l
def len (l : List Bool) := l.length
def guided (l : List Bool) := Advice.assisted l 6 Bool
def unaided (l : List Bool) := Advice.assisted l 6 Unit
def foresight (l : List Bool) := Preview.knows l false 6
def rail := Nine.rail 6 17

def HelpLaw : Prop :=
tracks (fun l => implies (leN (len l) 17) (guided l))

def NoLaw : Prop :=
negP (unaided rail)

def FarLaw : Prop :=
allN (fun d => negP (foresight rail d))

def ContrastLaw : Prop :=
both (guided rail) (allN (fun d => negP (foresight rail d)))

theorem help_law : HelpLaw := by
  exact Advice.seventeen.1

theorem no_law : NoLaw := by
  exact Advice.seventeen.2.1

theorem far_law : FarLaw := by
  exact Advice.seventeen.2.2

theorem contrast_law : ContrastLaw := by
  exact ⟨help_law rail (by simp [leN, len, rail, Nine.rail]),far_law⟩

end AdvicePreview

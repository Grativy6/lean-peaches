import Replacement
import MixedPrices
open ExactCut
noncomputable section

namespace CutMenus

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def reads (m d x : Nat) := ExactCut.separates m d (swap m x)
def twelve : List Nat := [1,16,49,64,1,64,16,16,49,49,32,2]
def corrects (qs : List Nat) := ExactCut.solves 16 17 qs 0 1
def grouped (qs : List Nat) := ∃ i j k, qs.Perm (Mixed.clean 16 i j k)

def OptionsLaw : Prop :=
allN (fun m => allN (fun d => allN (fun x =>
  implies (leN 2 m) (implies (leN 1 d) (implies (leN d (timesN 4 m))
   (iffP (reads m d x) (both (ltN d (timesN 2 m))
    (either (eqN x (timesN 4 m))
     (both (eqN d (nextN m)) (eqN x (nextN (timesN 2 m))))))))))))

def ChangeLaw : Prop :=
allN (fun d => implies (leN 1 d) (implies (leN d 64)
 (iffP (reads 16 d 33) (eqN d 17))))

def CorrectLaw : Prop :=
corrects twelve

def GroupLaw : Prop :=
negP (grouped twelve)

theorem options_law : OptionsLaw := by
  intro m d x hm pos lim
  exact ExactCut.options hm pos lim x

theorem change_law : ChangeLaw := by
  intro d pos hi
  have e : reads 16 d 33 ↔ d<32 ∧ (33=64 ∨ (d=17 ∧ 33=33)) := ExactCut.sixteen pos hi 33
  unfold iffP eqN
  rw [e]
  omega

theorem correct_law : CorrectLaw := by
  exact Mixed.at_two.1

theorem group_law : GroupLaw := by
  exact Mixed.at_two.2

end CutMenus

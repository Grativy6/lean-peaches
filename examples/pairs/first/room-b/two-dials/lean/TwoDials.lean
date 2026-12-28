import Exposure
noncomputable section
open TwoPrimes

namespace TwoDials

def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
def fitsNow (d k : Nat) := Fits 7 11 d k
def ask (d b : Nat) := if d < 9 then 0 else if d < b then 1 else 2

def FeeLaw : Prop :=
allN (fun d => allN (fun k => iffP (fitsNow d k) (leN (ask d 39) k)))

def FirstLaw : Prop :=
both (fitsNow 8 0) (negP (fitsNow 9 0))

def NextLaw : Prop :=
both (fitsNow 38 1) (negP (fitsNow 39 1))

theorem fee_law : FeeLaw := by
  intro d k
  exact TwoPrimes.at_seven_eleven (bits:=k) (D:=d)

theorem first_law : FirstLaw := by
  exact ⟨(fee_law 8 0).mpr (by unfold leN ask; decide),
    fun h => (by unfold leN ask; decide : ¬ leN (ask 9 39) 0) ((fee_law _ _).mp h)⟩

theorem next_law : NextLaw := by
  exact ⟨(fee_law 38 1).mpr (by unfold leN ask; decide),
    fun h => (by unfold leN ask; decide : ¬ leN (ask 39 39) 1) ((fee_law _ _).mp h)⟩

end TwoDials

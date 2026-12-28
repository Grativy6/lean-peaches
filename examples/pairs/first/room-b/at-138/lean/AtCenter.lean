import OneDepth
open Stripes Stripes.Reentry Window.Settling
noncomputable section
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace AtCenter

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def noRow : Prop := False
def cell (k q d w r : Nat) := d=q ∧ k%2^w=r
def reports (k q n : Nat) := n=loss (cleared k) 138 q
def agrees (p x y : Nat) := x%2^p=y%2^p

def Found : Nat → Nat → Prop :=
fun k q =>
  either (cell k q 8 9 187) (
  either (cell k q 8 9 206) (
  either (cell k q 8 9 315) (
  either (cell k q 8 9 334) (
  either (cell k q 9 11 1102) (
  either (cell k q 9 11 1614) (
  either (cell k q 9 10 571) (
  either (cell k q 10 13 78) (
  either (cell k q 10 13 6222) (
  either (cell k q 11 15 10318) (
  either (cell k q 11 15 18510) (
  either (cell k q 12 17 26702) (
  either (cell k q 12 17 59470) (
  either (cell k q 13 18 125006) (
  either (cell k q 70 76 26589047229808068520014) (
  either (cell k q 70 76 45478513161286649374798) (
  either (cell k q 70 76 64367979092765230229582) (
  either (cell k q 72 74 1745151667409802762299) (
  either (cell k q 72 74 6467518150279447975995) (
  either (cell k q 72 74 15912251116018738403387) (noRow))))))))))))))))))))

def EveryLaw : Prop :=
allN (fun k => allN (fun q => implies (leN 8 q) (allN (fun n =>
 iffP (reports k q n)
 (either (both (Found k q) (eqN n 2)) (both (negP (Found k q)) (eqN n 0)))))))

def SingleLaw : Prop :=
allN (fun k => allN (fun q => allN (fun r => implies (leN 8 q) (implies (leN 8 r)
  (implies (reports k q 2) (implies (reports k r 2) (eqN q r)))))))

def ClearLaw : Prop :=
allN (fun k => allN (fun q => implies (either (both (leN 14 q) (leN q 69)) (leN 73 q))
 (reports k q 0)))

def Selects : Nat → Prop :=
fun p => allN (fun k => allN (fun l => allN (fun q => allN (fun r =>
  implies (agrees p k l) (implies (leN 8 q) (implies (leN 8 r)
  (implies (reports k q 2) (implies (reports l r 2) (eqN q r)))))))))

def Decides : Nat → Prop :=
fun p => allN (fun k => allN (fun l => implies (agrees p k l)
  (allN (fun q => implies (leN 8 q) (allN (fun n => iffP (reports k q n) (reports l q n)))))))

def LocationLaw : Prop :=
allN (fun p => iffP (Selects p) (leN 18 p))

def RecordLaw : Prop :=
allN (fun p => iffP (Decides p) (leN 76 p))

theorem table (k q : Nat) (lo : 8≤q) :
    Found k q ↔ (if q < 14 then earlyTest k q else lateTest k q) := by
  by_cases h : q<14
  · rw [ite_eq_left h]
    interval_cases q <;> norm_num [Found,either,cell,noRow,earlyTest]
  rw [ite_eq_right h]
  have r : k%2^76%2^74=k%2^74 := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 74≤76))
  have s : k%2^74%2^72=k%2^72 := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 72≤74))
  norm_num [Found,either,cell,noRow,lateTest,evenX,oddX]
  omega

theorem every_law : EveryLaw := by
  intro k q h n
  have fit : 138<2^q := lt_of_lt_of_le (by decide : 138<2^8)
    (Nat.pow_le_pow_right (by decide) h)
  unfold reports iffP either both negP eqN
  rw [Stripes.Reentry.every_depth k fit,table k q h]
  split <;> split <;> tauto

theorem single_law : SingleLaw := by
  intro k q r l h a b
  exact OneDepth.unique_law k q r l h (Eq.symm a) (Eq.symm b)

theorem clear_law : ClearLaw := by
  intro k q gap
  unfold leN both either at gap
  apply (every_law k q (by unfold leN;omega) 0).mpr
  right
  exact ⟨by simp only [negP, Found, either, cell, noRow]; grind,rfl⟩

theorem location_law : LocationLaw := by
  intro p
  have m : Selects p ↔ OneDepth.Selects p :=
    ⟨fun h k l q r a b c u v => h k l q r a b c (Eq.symm u) (Eq.symm v),
     fun h k l q r a b c u v => h k l q r a b c (Eq.symm u) (Eq.symm v)⟩
  exact m.trans (OneDepth.select_law p)

theorem record_law : RecordLaw := by
  intro p
  have m : Decides p ↔ OneDepth.Decides p := by
    constructor
    · intro h k l a q lo
      exact (h k l a q lo _).mp rfl
    · intro h k l a q lo n
      exact iff_of_eq (congrArg (fun v => n=v) (h k l a q lo))
  exact m.trans (OneDepth.decide_law p)

end AtCenter

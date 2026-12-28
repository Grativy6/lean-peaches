import ThreeBills
open Window.PowerGap
set_option maxRecDepth 16384
set_option exponentiation.threshold 16384
noncomputable section

namespace Seventeen

def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def timesN (a b : Nat) := a*b
def data := Earlier.Counts ∧ Steps.stepData
def extra := Earlier.Other
def wide := Steps.wide
def start (k d : Nat) := 2^d≤k
def expense := Outruns
def basic := Steps.global
def mid := Steps.middle
def high := Steps.late
def trigger := Steps.report
def plan (k : Nat) := Steps.protects k 17
def target (k n : Nat) := Steps.passes k n 17
def dyadic (e : Nat) := Steps.protects (2^e) 17
def foreverAt (e : Nat) := ∀ k, 2^e≤k → Steps.protects k 17

def OriginalLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n) (expense k n 62))))

def LongLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n)
 (implies (wide k n) (expense k n 24)))))

def OldLargeLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n)
 (implies (start k (timesN 8 1024)) (expense k n 18)))))

def NewLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n)
 (both (expense k n 47) (both (implies (wide k n) (expense k n 9))
 (both (implies (start k 672) (expense k n 2)) (implies (start k 756) (expense k n 0))))))))

def BasicLaw : Prop :=
allN (fun c => iffP (basic c) (leN 47 c))

def MidLaw : Prop :=
allN (fun c => iffP (mid c) (leN 9 c))

def HighLaw : Prop :=
allN (fun c => iffP (high c) (leN 2 c))

def PlanLaw : Prop :=
allN (fun k => iffP (plan k) (trigger k))

def DyadicLaw : Prop :=
allN (fun e => iffP (dyadic e)
  (either (both (leN 924 e) (leN e 979)) (leN 1008 e)))

def PermanentLaw : Prop :=
allN (fun e => iffP (foreverAt e) (leN 1008 e))

def GapLaw : Prop :=
both (dyadic 979) (both (negP (dyadic 980))
 (both (negP (dyadic 1007)) (dyadic 1008)))

def HitLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
 implies (extra k n) (implies (trigger k) (target k n)))))

theorem original_law : OriginalLaw := by
  intro _ _ _ h
  exact Window.PowerGap.power_all h.1 h.2.1 h.2.2

theorem long_law : LongLaw := by
  intro _ _ _ h w
  exact Window.PowerGap.power_long h.1 h.2.1 h.2.2 w

theorem old_large_law : OldLargeLaw := by
  intro _ _ _ h big
  exact Window.PowerGap.power_main big h.2.1 h.2.2

theorem new_law : NewLaw := by
  intro _ k n h
  have m := Steps.real_model h
  exact ⟨Steps.any m,Steps.mid m,Steps.high m.2.2.2.2,Steps.higher m.2.2.2.2⟩

theorem basic_law : BasicLaw := by
  exact Steps.global_price

theorem mid_law : MidLaw := by
  exact Steps.wide_price

theorem high_law : HighLaw := by
  exact Steps.high_price

theorem plan_law : PlanLaw := by
  exact Steps.seventeen

theorem dyadic_law : DyadicLaw := by
  exact Steps.dyadic

theorem permanent_law : PermanentLaw := by
  exact Steps.first_permanent

theorem gap_law : GapLaw := by
  unfold GapLaw both negP dyadic
  simp only [Steps.dyadic]
  omega

theorem hit_law : HitLaw := by
  intro _ _ _ hit h
  exact Steps.starts (Steps.real_model hit) h

end Seventeen

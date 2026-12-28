import Calibrated
import DoubleGap
namespace EarlySign
open LastSign
open LastSign.Table
def allN (p : Nat → Prop) := ∀ x,p x
def allB (p : Bool → Prop) := ∀ x,p x
def allF (p : Nat) (h : Frame p → Prop) := ∀ u,h u
def allC (p : (Nat → Nat) → Prop) := ∀ c,p c
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def ltN (x y : Nat) := x<y
def leN (x y : Nat) := x≤y
def addN (x y : Nat) := x+y
def subN (x y : Nat) := x-y
def times (x y : Nat) := x*y
def minimum (x y : Nat) := min x y
def power (x y : Nat) := x^y
def yes (x : Bool) := x=true
def onBit := true
def pos := false
def neg := true
def magnitude := LastSign.mag
def absLast (down : Bool) := Int.natAbs (if down then -(17:ℤ) else 17)
def invertible {p : Nat} (u : Frame p) := u.twoUnit
def before {p : Nat} (u : Frame p) := u.earlier
def aligned {p : Nat} (u : Frame p) := u.positive
def moved {p : Nat} (u : Frame p) := u.negative
def certified {p : Nat} (u : Frame p) := u.valid
def equalImage {p : Nat} (u : Frame p) := u.same
def enough {p : Nat} (u : Frame p) := u.possible
def tryPower {p : Nat} (u : Frame p) (d : Nat) (c : Nat → Nat) (down : Bool) :=
  u.raw (d+1) d c (if down then -((p:u.R)^d) else (p:u.R)^d) ((p:u.R)^d)
def bitN := Table.bit
def exponent := Table.exp
def reading := Table.score
def contact := Table.scalar
def isFull := Table.full
def fits := Table.admissible
def gap := Gap.image
def sameGap (a : Nat) := ∀ y,Gap.reaches a false y ↔ Gap.reaches a true y
def modN (a b : Nat) := a%b
def factor (a : Nat) := if a%2=0 then 4 else 2
def start (n : Nat) := pivot (fun _ _ => True) first n
def thenAt (x : Bool) (n : Nat) := pivot (fun a b => x=true → first a b=0) second n
def endAt (x y down : Bool) (n : Nat) := pivot (allow x y) (last down) n
def exampleOut (n : Nat) :=
  first (-612,-34,3) (2,0,0) = 0 ∧ second (-612,-34,3) (2,0,0) = 0 ∧
  last false (-612,-34,3) (2,0,0) = 0 ∧ last true (-612,-34,3) (2,0,0) = -(n:ℤ)
def pairCost (down : Bool) (n : Nat) := pivot changed (fresh down) n
def renewed (j a b : Nat) :=
  pivot changed freshMiddle j ∧ pivot bothChanged (fresh false) a ∧ pivot bothChanged (fresh true) b
def newOut (a b : Nat) :=
  bothChanged (-18,-1,0) (1,0,0) ∧ fresh false (-18,-1,0) (1,0,0) = -(a:ℤ) ∧
  fresh true (-18,-1,0) (1,0,0) = -(b:ℤ)

def depth : Nat → Nat → Nat :=
  fun k s => subN (subN k 1) s

def num : Bool → Bool → Nat :=
  fun x y => addN (bitN x) (bitN y)

def proper : Bool → Bool → Bool → Prop :=
  fun x y w => deny (both (yes x) (both (yes y) (yes w)))

def OriginalLaw : Prop :=
  both (eqN (addN 17 (minimum 2 (subN 2 1))) 18) (eqN (addN 17 2) 19)

def MarksLaw : Prop :=
  allB (fun f =>
    both (eqN (magnitude 17 1 1) 306) (both (eqN (magnitude 17 1 2) 595) (eqN (absLast f) 17)))

def EarlierLaw : Prop :=
  allN (fun p => allF p (fun u => allN (fun r =>
    allN (fun d =>
    before u r d r))))

def AlignedLaw : Prop :=
  allN (fun p => allF p (fun u => allN (fun r =>
    allN (fun d =>
    aligned u r d r))))

def MovedLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun r => allN (fun d =>
    moved u r d (minimum r d))))))

def BinaryLaw : Prop :=
  allF 2 (fun u => allN (fun r => allN (fun d =>
    moved u r d (minimum r (addN d 1)))))

def CalibratedLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun r => allN (fun d => given (leN r (addN d 1)) (
    certified u r d r (minimum r d)))))))

def StrictLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun d => allC (fun c =>
    both (deny (tryPower u d c pos)) (tryPower u d c neg))))))

def DepthLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun r => allN (fun d => given (leN r (addN d 1)) (
    allC (fun c =>
    iffP (equalImage u r d c) (leN r d))))))))

def ScaleLaw : Prop :=
  allN (fun k => allN (fun s => given (ltN s k) (
    allN (fun p => allN (fun a =>
    both (eqN (times (power p s) (magnitude p (depth k s) a)) (magnitude p (subN k 1) a))
      (eqN (times (power p s) (power p (depth k s))) (power p (subN k 1))))))))

def TradeLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun k => allN (fun s => given (ltN s k) (
    allN (fun b => allC (fun c =>
    iffP (enough u k b s c) (leN k (addN s b))))))))))

def ControlLaw : Prop :=
  allF 2 (fun u => allN (fun r => allN (fun d =>
    given (leN r (addN d 1)) (allC (fun c =>
    equalImage u r d c)))))

def NoPairLaw : Prop :=
  allF 2 (fun u => allN (fun k => allN (fun s =>
    allC (fun c =>
    deny (enough u k 1 s c)))))

def ProfilesLaw : Prop :=
  allF 17 (fun u => given (invertible u) (allB (fun x =>
    allB (fun y =>
    both (certified u 0 1 0 0) (both (certified u (bitN x) 1 (bitN x) (bitN x))
      (certified u (num x y) 1 (exponent x y pos) (exponent x y neg)))))))

def IntegerLaw : Prop :=
  allB (fun x => allB (fun y => allB (fun f =>
    both (start 0) (both (thenAt x (bitN x)) (endAt x y f (exponent x y f))))))

def WitnessLaw : Prop :=
  exampleOut 68

def CompleteLaw : Prop :=
  allB (fun x => allB (fun y => allB (fun w =>
    both (eqN (reading x y w pos) (contact x y w))
      (eqN (addN (reading x y w neg) (isFull x y w)) (contact x y w)))))

def ProperLaw : Prop :=
  allB (fun x => allB (fun y => allB (fun w =>
    iffP (eqN (reading x y w pos) (reading x y w neg)) (proper x y w))))

def ValuesLaw : Prop :=
  both (eqN (reading onBit onBit onBit pos) 19) (eqN (reading onBit onBit onBit neg) 18)

def BudgetLaw : Prop :=
  allN (fun z =>
    iffP (fits z) (either (eqN z 18) (eqN z 19)))

def DiameterLaw : Prop :=
  allN (fun a => allN (fun b => given (fits a) (
    given (fits b) (
    both (leN a (addN b 1)) (leN b (addN a 1))))))

def PairLaw : Prop :=
  both (pairCost pos 1) (pairCost neg 0)

def FurtherLaw : Prop :=
  both (renewed 1 1 0) (newOut 51 53)

def GapLaw : Prop :=
  allN (fun a => both (gap a pos 2) (gap a neg (factor a)))

def SpacingLaw : Prop :=
  allN (fun a => iffP (sameGap a) (eqN (modN a 2) 1))

theorem gap_law : GapLaw := by
  intro a
  exact ⟨Gap.plus a,Gap.minus a⟩

theorem spacing_law : SpacingLaw := by
  exact Gap.same

theorem original_law : OriginalLaw := by
  exact Peaches.Contact.seventeen

theorem marks_law : MarksLaw := by
  intro f
  cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem earlier_law : EarlierLaw := by
  intro p u r d
  exact u.previous r d

theorem aligned_law : AlignedLaw := by
  intro p u r d
  exact u.plus r d

theorem moved_law : MovedLaw := by
  intro p u hu r d
  exact u.minus hu r d

theorem binary_law : BinaryLaw := by
  intro u r d
  exact u.binary r d

theorem calibrated_law : CalibratedLaw := by
  intro p u hu r d h
  exact u.calibrated hu h

theorem strict_law : StrictLaw := by
  intro p u hu d c
  exact u.strict hu c

theorem depth_law : DepthLaw := by
  intro p u hu r d h c
  exact u.detect hu h c

theorem scale_law : ScaleLaw := by
  intro k s h p a
  exact LastSign.scale h p a

theorem trade_law : TradeLaw := by
  intro p u hu k s h b c
  exact u.trade hu h b c

theorem control_law : ControlLaw := by
  intro u r d h c
  exact u.control h c

theorem no_pair_law : NoPairLaw := by
  intro u k s c
  exact u.no_pair k s c

theorem profiles_law : ProfilesLaw := by
  intro u hu x y
  exact Table.profiles u hu x y

theorem integer_law : IntegerLaw := by
  intro x y f
  exact ⟨first_cost,second_cost x,last_cost x y f⟩

theorem witness_law : WitnessLaw := by
  exact Table.actual

theorem complete_law : CompleteLaw := by
  exact Table.complete

theorem proper_law : ProperLaw := by
  exact Table.clash

theorem values_law : ValuesLaw := by
  exact Table.values

theorem budget_law : BudgetLaw := by
  exact Table.window

theorem diameter_law : DiameterLaw := by
  intro a b u v
  have h := abs_le.mp (Table.envelope a b u v)
  have f : (a:ℝ) ≤ (b:ℝ)+1 := by linarith
  have g : (b:ℝ) ≤ (a:ℝ)+1 := by linarith
  exact ⟨by exact_mod_cast f,by exact_mod_cast g⟩

theorem pair_law : PairLaw := by
  exact Table.rescaled

theorem further_law : FurtherLaw := by
  exact ⟨Table.beyond,Table.after_numbers⟩

end EarlySign

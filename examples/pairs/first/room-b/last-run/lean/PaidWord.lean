import EarnedDigits
import SameThree
open Window.K Window.Warning Window.Turn Window.Warning.Lift
noncomputable section
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

namespace PaidWord

def eqN (a b : Nat) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def allN (f : Nat → Prop) := ∀ i, f i
abbrev Index := Nat
def allI (f : Index → Prop) := ∀ i, f i
def leI (a b : Index) := a ≤ b
def before (n u : Nat) := n.log2<u
def hit (n : Nat) := Extra n 16
def early := ExtraRun.front
def addresses :=
  ∀ n, Later n → ∃ m : ℕ, 2^105 ≤ m ∧ m < 2^8209 ∧
    (2:ℤ)^8209 ∣ (n:ℤ)-m ∧
    ∃ i : Fin 16, (((2:ℤ)^64 * ExtraRun.evaluateAt m - 1) % 2^ExtraRun.count).toNat=ExtraRun.word i
def clean := ExtraRun.clean
def tails := ExtraRun.endings
def rules := Receipt.Enough
def cleanBudget := ExtraRun.saved
def clear := ExtraRun.Cleared
def finalBudget := ExtraRun.settled
def firstMatch (d i : Index) := ExtraRun.Agrees (ExtraRun.word 14) (ExtraRun.tail 0) d i
def shortMatch (d i : Index) := ExtraRun.Agrees (ExtraRun.word 11) (ExtraRun.tail 1) d i

def OriginalLaw : Prop :=
implies early (implies clean (allN (fun n => implies (before n 33554432)
  (iffP (hit n) (eqN n 33)))))

def CleanPriceLaw : Prop :=
allI (fun u => iffP (cleanBudget u) (leI u 33554434))

def TwoMoreLaw : Prop :=
implies early (implies clean (allN (fun n => implies (before n 33554434)
  (iffP (hit n) (eqN n 33)))))

def AddressLaw : Prop :=
allI (fun d => iffP (rules d) (leI 3 d))

def SuffixLaw : Prop :=
allI (fun d => iffP (clear d 8278) (leI 18 d))

def OffsetLaw : Prop :=
allI (fun stop => iffP (clear 18 stop) (leI stop 8278))

def OneShortLaw : Prop :=
shortMatch 17 3888

def EdgeLaw : Prop :=
firstMatch 7 8278

def ContinueLaw : Prop :=
allI (fun d => implies (leI 7 d) (firstMatch d 8278))

def FinalPriceLaw : Prop :=
allI (fun u => iffP (finalBudget u) (leI u 33555469))

def LongerLaw : Prop :=
implies addresses (implies clean (implies tails (allN (fun n =>
  implies (before n 33555469) (iffP (hit n) (eqN n 33))))))

theorem original_law : OriginalLaw := by
  intro _ _
  exact Window.Turn.exact_warning

theorem clean_price_law : CleanPriceLaw := by
  exact ExtraRun.clean_limit

theorem two_more_law : TwoMoreLaw := by
  intro _ _ n
  exact ExtraRun.quick n _ le_rfl

theorem address_law : AddressLaw := by
  exact Receipt.exact_price

theorem suffix_law : SuffixLaw := by
  exact ExtraRun.price

theorem offset_law : OffsetLaw := by
  exact ExtraRun.range

theorem one_short_law : OneShortLaw := by
  exact ExtraRun.seventeen

theorem edge_law : EdgeLaw := by
  exact ExtraRun.seven

theorem continue_law : ContinueLaw := by
  intro d _
  exact ExtraRun.first d

theorem final_price_law : FinalPriceLaw := by
  exact ExtraRun.precise

theorem longer_law : LongerLaw := by
  intro _ _ _
  exact ExtraRun.result

end PaidWord

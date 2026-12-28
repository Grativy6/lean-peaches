import Whole16
namespace Winners
open Window.Cuts
abbrev Questions := Sheet
abbrev Fees := Tariff
def allN (f : Nat → Prop) := ∀ n,f n
def allF (f : Fees → Prop) := ∀ p,f p
def allQ (f : Questions → Prop) := ∀ xs,f xs
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def lengthQ (xs : Questions) := xs.length
def scheduled (xs : Questions) := xs∈pool
def numberQ := pool.length
def fee := bill
def filled := decodes
def short := small
def order := lowerBound
def pureBound := pureFloor
def ranked := possible
def represented := sameKey
def totalWin := whole

def ThresholdLaw : Prop :=
  allQ (fun xs => iffP (filled xs) (wins xs))

def MinimumLaw : Prop :=
  allQ (fun xs => given (wins xs) (leN 16 (lengthQ xs)))

def CatalogueLaw : Prop :=
  allQ (fun xs => iffP (listed xs) (short xs))

def CensusLaw : Prop :=
  exactCount short 1949

def PoolLaw : Prop :=
  both (eqN numberQ 61) (allQ (fun xs => given (scheduled xs) (short xs)))

def PriceLaw : Prop :=
  allF (fun p => allN (fun v => iffP (order p v) (pureBound p v)))

def AverageLaw : Prop :=
  allF (fun p => allN (fun v => allN (fun i => allN (fun j => allN (fun k =>
    allQ (fun zs => given (regular i j k zs) (given (order p v)
      (iffP (eqN (fee p (pieces i j k zs)) v) (paid p v i j k zs)))))))))

def UpperLaw : Prop :=
  allF (fun p => allN (fun v => given (distinct p) (atMost (winner p v) 8)))

def PricesLaw : Prop :=
  both (distinct rate) (order rate 548)

def EightLaw : Prop :=
  offered (winner rate 548) 8

def LoneLaw : Prop :=
  allQ (fun xs => iffP (ranked xs) (represented xs))

def CountLaw : Prop :=
  exactCount ranked 61

def TogetherLaw : Prop :=
  allF (fun p => allN (fun v => allN (fun i => allN (fun j => allN (fun k =>
    allQ (fun zs => given (distinct p) (given (regular i j k zs)
      (given (winner p v (pieces i j k zs)) (compatible i j k zs)))))))))

def PreserveLaw : Prop :=
  allF (fun p => allN (fun v => given (distinct p) (distinct (raised p v))))

def TransferLaw : Prop :=
  allF (fun p => allN (fun v => allQ (fun xs =>
    iffP (totalWin (raised p v) (target v) xs) (winner p v xs))))

def SurviveLaw : Prop :=
  allQ (fun xs => iffP (survives xs) (ranked xs))

def GlobalLaw : Prop :=
  exactCount survives 61

def IncreaseLaw : Prop :=
  both (distinct (raised rate 548)) (offered (totalWin (raised rate 548) (target 548)) 8)

theorem threshold_law : ThresholdLaw := by
  exact threshold

theorem minimum_law : MinimumLaw := by
  exact Window.Cuts.floor

theorem catalogue_law : CatalogueLaw := by
  exact catalogue

theorem census_law : CensusLaw := by
  refine ⟨Ladder.roster 16,Ladder.six_visits.1,?_⟩
  intro xs
  rw [Ladder.six_visits.2,short,small,←threshold]
  rfl

theorem pool_law : PoolLaw := by
  exact ⟨by unfold eqN numberQ; decide +kernel,pure_small⟩

theorem price_law : PriceLaw := by
  exact price

theorem average_law : AverageLaw := by
  intro p v i j k zs g h
  exact ⟨paid_if (quote ((price _ _).mp h)) g,all_paid g⟩

theorem upper_law : UpperLaw := by
  exact upper

theorem prices_law : PricesLaw := by
  exact ⟨injective,no_less⟩

theorem eight_law : EightLaw := by
  exact reached

theorem lone_law : LoneLaw := by
  exact iff_pure

theorem count_law : CountLaw := by
  exact count_lone

theorem together_law : TogetherLaw := by
  exact consistent

theorem preserve_law : PreserveLaw := by
  exact preserves

theorem transfer_law : TransferLaw := by
  exact transfer

theorem survive_law : SurviveLaw := by
  exact survivor

theorem global_law : GlobalLaw := by
  exact global_count

theorem increase_law : IncreaseLaw := by
  exact ⟨preserves _ _ injective,global_eight⟩

end Winners

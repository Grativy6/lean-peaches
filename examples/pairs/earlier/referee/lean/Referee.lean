import Together
namespace Referee
open Thumb Clerk
def allN (p : Nat → Prop) := ∀ n,p n
def allB (p : Bool → Prop) := ∀ b,p b
def allV (p : Board → Prop) := ∀ v,p v
def allT (p : Tags → Prop) := ∀ z,p z
def allH (p : Deadline.History → Prop) := ∀ h,p h
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def deny (p : Prop) := ¬p
def ltN (a b : Nat) := a<b
def leN (a b : Nat) := a≤b
def eqN (a b : Nat) := a=b
def eqB (a b : Bool) := a=b
def add (a b : Nat) := a+b
def sub (a b : Nat) := a-b
def twice (a : Nat) := 2*a
def possible := Council.Possible
def splitVote := Council.Ambiguous
def seats := Council.panel
def onTime := Deadline.Fits
def fits := Thumb.Fits
def whenMissing (w : Nat) := ∃ g, Deadline.Correct (Deadline.slice 5 w) 2 1 g
def solve (n k s m : Nat) := ∃ f, Correct (size n) k s m f
def sliced (n w k s m : Nat) := ∃ f, Correct (slice n w) k s m f
def bad (b : Bool) := votes (!b)
def anyTags (b : Bool) (k s m : Nat) (v : Board) :=
  ∃ z, allowed (blanks v) k s m z ∧ truth k z v b
def aligned (z : Tags) (v : Board) := z.length = blanks v
def live (k : Nat) (z : Tags) (v : Board) := ∃ b, truth k z v b
def originals (k s : Nat) (h : Deadline.History) := ∃ b, Deadline.Valid b k s h
def history := Deadline.Valid
def oldBit := Deadline.decisive
def oldMajority (h : Deadline.History) := Deadline.majority (Deadline.erase h)
def minSignal (w k s m : Nat) := low w s m ≤ high w k
def built (e : Bool) (d w k s m a : Nat) :=
  works e d w k s m a (encode e d w k) (decode e d w k)

def ChairLaw : Prop :=
both (possible true 2 0 (seats 2 1 1))
    (both (deny (possible false 2 0 (seats 2 1 1)))
    (splitVote 2 0 (seats 2 2 0)))
def BlankLaw : Prop :=
allN (fun w =>
  implies (leN w 3)
  (iffP (whenMissing w) (deny (eqN w 1))))
def ThumbLaw : Prop :=
allN (fun n => allN (fun k => allN (fun s => allN (fun m =>
  iffP (solve n k s m) (ltN (add (add (twice k) s) m) n)))))
def SliceLaw : Prop :=
allN (fun n => allN (fun w => allN (fun k => allN (fun s => allN (fun m =>
  implies (leN w n)
  (iffP (sliced n w k s m) (ltN (twice k) (add (sub n w) (twice (sub w (add s m)))))))))))
def FirstLaw : Prop :=
allB (fun b => allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (fits b k s m v) (possible b k (add s m) v))))))
def SecondLaw : Prop :=
allB (fun b => allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (fits b k s m v) (onTime b k (add s m) v))))))
def EarlierLaw : Prop :=
allN (fun k => allN (fun s => allH (fun h =>
  implies (originals k s h)
  (allB (fun b =>
  iffP (history b k s h) (either (eqB (oldBit k h) false) (eqB (oldMajority h) b)))))))
def TaggedLaw : Prop :=
allN (fun k => allT (fun z => allV (fun v => allB (fun b =>
  implies (aligned z v)
  (iffP (truth k z v b) (leN (add (bad b v) (spent z)) k))))))
def EraseLaw : Prop :=
allB (fun b => allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (anyTags b k s m v) (fits b k s m v))))))
def BoundLaw : Prop :=
allN (fun w => allN (fun k => allN (fun s => allN (fun m => allT (fun z =>
  implies (allowed w k s m z)
  (both (leN (low w s m) (spent z))
    (leN (spent z) (high w k))))))))
def PrepareLaw : Prop :=
allN (fun w => allN (fun k => allN (fun s => allN (fun m => allN (fun r =>
  implies (leN (low w s m) r)
  (implies (leN r (high w k))
  (both (allowed w k s m (prepared w s m r))
    (eqN (spent (prepared w s m r)) r))))))))
def BitLaw : Prop :=
allN (fun k => allV (fun v => allT (fun z =>
  implies (aligned z v)
  (implies (live k z v)
  (allB (fun b =>
  iffP (truth k z v b) (either (eqB (knows k z v) false) (eqB (majority v) b))))))))
def CollapseLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allT (fun z => allV (fun v => allB (fun b =>
  implies (allowed w k s m z)
  (implies (visible d w v)
  (implies (needed e k z v)
  (iffP (truth k z v b) (leN (bad b v) (signal e d k (spent z)))))))))))))))
def UpperLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allN (fun a =>
  implies (leN (price e d w k s m) a)
  (built e d w k s m a))))))))
def PriceLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allN (fun a =>
  iffP (can e d w k s m a) (leN (price e d w k s m) a))))))))
def AgreementLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allT (fun x => allT (fun z =>
  implies (allowed w k s m x)
  (implies (allowed w k s m z)
  (iffP (agree e d w k x z) (together e d (level d k (spent x)) (level d k (spent z)))))))))))))
def SmallLaw : Prop :=
allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m =>
  implies (ltN (add d w) 5)
  (can false d w k s m 2))))))
def SampleLaw : Prop :=
both (eqN (price false 3 2 3 1 1) 3)
    (eqN (price true 3 2 3 1 1) 3)
def CostLaw : Prop :=
allN (fun r =>
  eqN (price false (twice r) r (twice r) r 0) (add r 1))
def DisclosureLaw : Prop :=
allN (fun r =>
  leaks r)
def ContradictionLaw : Prop :=
allN (fun r =>
  both (eqN (price false (twice r) r r r 0) 1)
    (eqN (price true (twice r) r r r 0) (add r 1)))
def SameLaw : Prop :=
allN (fun k => allT (fun z => allV (fun v =>
  implies (aligned z v)
  (iffP (common k z v) (both (truth k z v true)
    (both (truth k z v false)
    (leN (add (add (replies v) (masks z)) (twice (spent z))) (twice k))))))))
def RestoreLaw : Prop :=
allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (sameWorld k s m v) (both (fits true k s m v)
    (both (fits false k s m v)
    (leN (add (add (replies v) (sub (blanks v) s)) (low (blanks v) s m)) (twice k))))))))

theorem chair_law : ChairLaw := by
  exact Council.refusal_breaks_tie
theorem blank_law : BlankLaw := by
  exact Deadline.one_blank_is_hardest
theorem thumb_law : ThumbLaw := by
  exact Thumb.thumb_iff
theorem slice_law : SliceLaw := by
  exact Thumb.fixed_blanks_iff
theorem first_law : FirstLaw := by
  exact Clerk.council_iff
theorem second_law : SecondLaw := by
  exact Clerk.deadline_iff
theorem earlier_law : EarlierLaw := by
  exact Deadline.one_bit_iff
theorem tagged_law : TaggedLaw := by
  intro _ _ _ b; exact Clerk.truth_iff b
theorem erase_law : EraseLaw := by
  exact Clerk.erase_causes
theorem bound_law : BoundLaw := by
  intro _ _ _ _ _; exact Clerk.limits
theorem prepare_law : PrepareLaw := by
  intro _ _ _ _ _; exact Clerk.prepare
theorem bit_law : BitLaw := by
  intro _ _ _; exact Clerk.one_bit
theorem collapse_law : CollapseLaw := by
  intro _ _ _ _ _ _ _ _ b p q r; exact Clerk.collapse p q r b
theorem upper_law : UpperLaw := by
  intro _ _ _ _ _ _ _; exact Clerk.upper
theorem price_law : PriceLaw := by
  exact Clerk.price_iff
theorem agreement_law : AgreementLaw := by
  intro _ _ _ _ _ _ _ _; exact Clerk.agree_iff
theorem small_law : SmallLaw := by
  exact Clerk.smallest
theorem sample_law : SampleLaw := by
  exact Clerk.sample
theorem cost_law : CostLaw := by
  exact Clerk.without_votes
theorem disclosure_law : DisclosureLaw := by
  exact Clerk.disclosure
theorem contradiction_law : ContradictionLaw := by
  exact Clerk.contradiction
theorem same_law : SameLaw := by
  intro _ _ _; exact Clerk.common_iff
theorem restore_law : RestoreLaw := by
  exact Clerk.paid
end Referee

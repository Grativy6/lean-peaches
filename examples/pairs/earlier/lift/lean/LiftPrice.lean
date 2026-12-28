import Clock
namespace LiftPrice
open Lift
open EveryThirdTick.StrideStory
def allN (p : Nat → Prop) := ∀ n,p n
def allL (p : List Nat → Prop) := ∀ t,p t
def allM (p : (Nat → Prop) → Prop) := ∀ m,p m
def allR (p : Schedules → Prop) := ∀ m,p m
def both (a b : Prop) := a ∧ b
def implies (a b : Prop) := a → b
def iffP (a b : Prop) := a ↔ b
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def positive (a : Nat) := 0<a
def nilTicks : List Nat := []
def keep (a b : List Nat) := a=b
def unordered (a b : List Nat) := a.Perm b
def quotient := Nat.div
def width (N s : Nat) := Nat.gcd s N
def lesser := Nat.min
def codes (b : Nat) := 2^b
def still := ElevatorBits.CanDecode
def identifies (N : Nat) (ts : List Nat) :=
  Function.Injective (TraceLower.record (TraceLower.meter (N:=N)) ts)
def phases (N : Nat) (ts : List Nat) := ∀ r,0<r → r<N → ∃ t∈ts,t%N=r
def full (N s : Nat) := Function.Injective (fun i : Fin N => tape N s i.val)
def live (m : Nat → Prop) := ∃ s,m s
def carry := SharedLift.Portable
def bound (N K : Nat) (m : Nat → Prop) := ∀ s,m s → width N s≤K
def pair := SharedLift.pair
def remainder := Nat.mod
def earlier (a b : Nat) := a<b
def tapeEq (n s i j : Nat) := tape n s i=tape n s j
def found (o : Option Nat) (x : Nat) := o=some x
def holds (n k : Nat) (m : Schedules) := Lift.offered n k m
def blindSum := Lift.blindRead (fun i => i%8)

def LabelsLaw : Prop :=
allN (fun n => allN (fun g => allN (fun k =>
  implies (positive g)
  (iffP (still n g k) (leN (lesser n g) k)))))
def MeterLaw : Prop :=
allN (fun n => allN (fun g => allN (fun b =>
  implies (positive g)
  (iffP (still n g (codes b)) (leN (lesser n g) (codes b))))))
def ShadowLaw : Prop :=
allN (fun n => allL (fun ts =>
  iffP (identifies n ts) (phases n ts)))
def StrideLaw : Prop :=
allN (fun n => allN (fun s =>
  implies (positive n)
  (iffP (full n s) (eqN (width n s) 1))))
def CycleLaw : Prop :=
allN (fun n => allN (fun s => allN (fun i => allN (fun j =>
  implies (positive n)
  (iffP (tapeEq n s i j) (eqN (quotient i (width n s)) (quotient j (width n s))))))))
def ShuffleLaw : Prop :=
allN (fun n => allN (fun s => allN (fun i => allL (fun xs =>
  implies (positive n)
  (implies (unordered xs (tape n s i))
  (eqN (unpack n s xs) (quotient i (width n s))))))))
def AdvanceLaw : Prop :=
allN (fun n => allN (fun k => allM (fun menu =>
  implies (positive n)
  (implies (live menu)
  (iffP (carry n k menu) (bound n k menu))))))
def PairLaw : Prop :=
allN (fun k =>
  iffP (carry 12 k pair) (leN 4 k))
def StrictLaw : Prop :=
allN (fun n => allL (fun ts => allN (fun i => allN (fun j =>
  implies (leN i j)
  (implies (ltN j n)
  (implies (separates n i j ts)
  (earlier (score n ts i) (score n ts j))))))))
def ScheduleLaw : Prop :=
allN (fun n => allN (fun k => allR (fun routes =>
  implies (positive k)
  (iffP (holds n k routes) (windows n k routes)))))
def ReadLaw : Prop :=
allN (fun n => allN (fun k => allR (fun routes =>
  implies (positive k)
  (implies (windows n k routes)
  (readable n k routes)))))
def HitsLaw : Prop :=
allN (fun n => allN (fun k => allN (fun e => allL (fun ts =>
  iffP (windows n k (lostMenu ts e)) (robust n k e ts)))))
def LossLaw : Prop :=
allN (fun n => allN (fun k => allN (fun e => allL (fun ts =>
  implies (positive k)
  (iffP (holds n k (lostMenu ts e)) (robust n k e ts))))))
def FindLaw : Prop :=
allN (fun n => allN (fun k => allN (fun e => allL (fun ts => allL (fun xs => allN (fun i =>
  implies (robust n k e ts)
  (implies (positive k)
  (implies (lostMenu ts e xs)
  (implies (ltN i n)
  (allL (fun ys =>
  implies (unordered ys (trace n xs i))
  (found (locate n k xs ys (remainder i k)) i))))))))))))
def TwiceLaw : Prop :=
robust 12 4 1 ticks
def VeilLaw : Prop :=
allN (fun i =>
  implies (ltN i 8)
  (both (lostMenu ticks 1 (remaining i)) (keep (trace 12 (remaining i) i) shared)))
def PostedLaw : Prop :=
allN (fun k =>
  iffP (posted k) (leN 4 k))
def BlindLaw : Prop :=
blindSum
def HiddenLaw : Prop :=
allN (fun k =>
  iffP (hidden k) (leN 8 k))

theorem labels_law : LabelsLaw := by
  intro _ _ _ p;exact ElevatorBits.labels_iff p
theorem meter_law : MeterLaw := by
  intro _ _ _ p;exact ElevatorBits.bits_iff p
theorem shadow_law : ShadowLaw := by
  intro _ ts;exact TraceLower.schedule_iff ts
theorem stride_law : StrideLaw := by
  intro _ s h;exact EveryThirdTick.StrideStory.full_iff h s
theorem cycle_law : CycleLaw := by
  intro _ s i j h;exact one_orbit_iff h s i j
theorem shuffle_law : ShuffleLaw := by
  intro _ s i _ h p;exact scrambled h s i p
theorem advance_law : AdvanceLaw := by
  exact SharedLift.minimum
theorem pair_law : PairLaw := by
  exact SharedLift.exampleCost
theorem strict_law : StrictLaw := by
  intro _ _ _ _ le hi yes;exact strict le hi yes
theorem schedule_law : ScheduleLaw := by
  exact windowPrice
theorem read_law : ReadLaw := by
  intro _ _ _ p ok;exact usable p ok
theorem hits_law : HitsLaw := by
  exact after
theorem loss_law : LossLaw := by
  exact erasures
theorem find_law : FindLaw := by
  intro _ _ _ _ _ _ ok pos sub lt;exact restored ok pos sub lt
theorem twice_law : TwiceLaw := by
  exact resilient
theorem veil_law : VeilLaw := by
  exact veil
theorem posted_law : PostedLaw := by
  exact postedPrice
theorem blind_law : BlindLaw := by
  exact blind
theorem hidden_law : HiddenLaw := by
  exact hiddenPrice
end LiftPrice

import Count
namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def seven := 7
def fifteen := 15
def bits7 (a b c d e f g : Bool) : Seen :=
  lead a (lead b (lead c (lead d (lead e (lead f (lead g empty))))))
-- R1 through R7. Seven triples, their complements, the full set.
def tray : Frame := [
  (bits7 true true true false false false false),
  (bits7 true false false true true false false),
  (bits7 true false false false false true true),
  (bits7 false true false true false true false),
  (bits7 false true false false true false true),
  (bits7 false false true true false false true),
  (bits7 false false true false true true false),
  (bits7 false false false true true true true),
  (bits7 false true true false false true true),
  (bits7 false true true true true false false),
  (bits7 true false true false true false true),
  (bits7 true false true true false true false),
  (bits7 true true false false true true false),
  (bits7 true true false true false false true),
  (bits7 true true true true true true true)]

def InventoryLaw : Prop :=
both (eqN (size tray) fifteen)
     (allSeen (fun s => eqN (load seven tray one s) one))

def SevenLaw : Prop :=
allN (fun m => iffP (FixedSize seven m zero zero one) (leN fifteen m))

def TailoredLaw : Prop :=
allN (fun m => iffP (Tailored seven m zero zero one) (leN fifteen m))

def PartitionLaw : Prop :=
allFrame (fun r => implies (eqN (size r) fifteen)
  (iffP (Works seven r zero zero one) (allSeen (fun s => eqN (load seven r one s) one))))

def SamePriceLaw : Prop :=
allFrame (fun r => iffP (Works seven r zero zero one)
  (CanPause seven (writeRows r (HalfRule seven)) zero zero one))

def penalty (r : Frame) (s : Seen) := if load 7 r 1 s = 1 then 1 else 2

theorem check_exact (r : Frame) (h : mass 7 (penalty r) = power 7) (s : Seen) :
    load 7 r 1 s = 1 := by
  have stable : stableOn 7 (penalty r) := by
    intro x y eq
    have e : load 7 r 1 x = load 7 r 1 y := stable_score 7 1 (empty::r) x y eq
    simp only [penalty,e]
  have each : ∀ z, 1 ≤ penalty r z := by
    intro z; unfold penalty; split <;> decide
  have done := every_one 7 _ stable each h s
  unfold penalty at done
  split at done
  · assumption
  · contradiction

theorem inventory_law : InventoryLaw := by
  exact ⟨rfl,check_exact tray (by decide +kernel)⟩

theorem partition_law : PartitionLaw := by
  intro r h
  refine (uniform_law 7 r 0 0 1).trans (tight_law 7 r 1 ?_)
  change size r = 15 at h
  change 128 = (size r + 1) * 8
  rw [h]

theorem seven_law : SevenLaw := by
  intro m
  constructor
  · intro fixed
    have p : 128 ≤ (m+1)*8 := floor_law 7 m ((order_law 7 m 0 0 1).mpr fixed)
    change 15 ≤ m
    omega
  · intro bound
    exact ⟨tray,bound,(partition_law _ inventory_law.1).mpr inventory_law.2⟩

theorem tailored_law : TailoredLaw :=
  fun m => (order_law _ _ _ _ _).trans (seven_law m)

theorem same_price_law : SamePriceLaw := by
  intro r
  have ok := (ceiling_law seven).1
  constructor
  · exact fun h => h _ ok
  · intro h
    apply (uniform_law _ _ _ _ _).mpr
    exact fun s => (balanced_law seven r s _).mpr
      ((trade_law seven _ ⟨_,wrote ok r⟩ 0 0 1).mp h s)
end OneStep

import ShortTrack
open PairOrder

namespace LastAddress

def eqN (a b : Nat) := a = b
def both (a b : Prop) := a ∧ b
def readAt (a : Nat) := (ShortTrack.mark a).val
def serves (k : Nat) := Rotation.supports ShortTrack.mark 16 k
def everyZig (p : (Nat → A) → Prop) := ∀ s, Turns.legal s 16 → zig s → p s
def endsHere (s : Nat → A) (z : Nat) :=
  ∀ p : Turns.legal s 16, ∀ h : zig s,
    Meter.final (Print.device (ShortTrack.layout p h)) 0 z

def ReaderLaw : Prop :=
serves 409

def EndpointLaw : Prop :=
everyZig (fun s => endsHere s 408)

def LabelLaw : Prop :=
both (eqN (readAt 408) 0) (eqN (readAt 407) 15)

theorem reader_law : ReaderLaw := by
  exact ShortTrack.sufficient

theorem endpoint_law : EndpointLaw := by
  intro s legal hp p h
  let B := ShortTrack.layout p h
  apply (Print.exact_sites B).mpr
  apply (Blocks.contains B _ (Nat.le_refl _) _).mpr
  refine ⟨16,Nat.le_refl _,?_⟩
  have last : (0 : PairOrder.A) ≠ s 15 := by
    have pin : (s 14).val < (s 15).val := hp 7 (by decide)
    intro e
    rw [← e] at pin
    exact Nat.not_lt_zero _ pin
  change ShortTrack.slot s 16 0 = 408
  simp [ShortTrack.slot, last, ShortTrack.bridge]

theorem label_law : LabelLaw := by
  unfold LabelLaw both eqN readAt
  decide

end LastAddress

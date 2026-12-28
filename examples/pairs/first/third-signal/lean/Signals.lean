import MoreLimits
noncomputable section
namespace Signals

abbrev Hint := Signal.Hint
abbrev Info := Signal.Info
abbrev Logic := Signal.Logic
abbrev Code := Signal.Code
abbrev Tag := Signal.Tag
def allN (f : Nat → Prop) := ∀ i, f i
def allHints (f : Hint → Prop) := ∀ h, f h
def allLogic (f : Logic → Prop) := ∀ g, f g
def allInfo (f : Info → Prop) := ∀ u, f u
def allCodes (f : Code → Prop) := ∀ c, f c
def someN (f : Nat → Prop) := ∃ i, f i
def someTag (f : Tag → Prop) := ∃ g, f g
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def eqN (a b : Nat) := a=b
def eqB (a b : Bool) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def addN (a b : Nat) := a+b
def scale (a : Nat) := 2^a
def count := Window.Spill.seen
def answers := Signal.answers
def protects := Signal.protects
def shared := Signal.shared
def known := Signal.known
def hidden := Signal.hidden
def tagBy := Signal.use
def bounded := Signal.bounded
def repeated := Signal.repeats
def raw := Signal.raw
def gate := Signal.pick
def parity := Signal.uniqueTruth
def commonRule := Signal.same
def special := Signal.guide
def enlarged := Signal.Plus.expanded
def price := Signal.Plus.price
def cycle := Signal.Plus.cycle
def plan := Signal.Plus.design
def hint := Signal.Plus.group
def dial := Signal.Plus.dial

def apart : Hint → Nat → Nat → Prop :=
  fun h i j => deny (eqB (h i) (h j))

def input : Hint → Prop :=
  fun h => either (apart h 11 46) (both (apart h 11 14) (apart h 11 29))

def plain : Hint → Prop :=
  fun h => both (apart h 11 14) (both (apart h 27 29) (apart h 91 123))

def stable : Hint → Prop :=
  fun h => both (plain h) (apart h 14 46)

def cheap : Hint → Prop :=
  fun h => both (stable h) (apart h 14 91)

def may : Info → Hint → Nat → Prop :=
  fun u h m => someTag (fun f => both (bounded m f) (answers u (tagBy h f)))

def periodic : Info → Hint → Nat → Nat → Prop :=
  fun u h m p => someTag (fun f => both (bounded m f) (both (answers u (tagBy h f)) (repeated p f)))

def cycling : Hint → Nat → Prop :=
  fun h m => someN (fun p => both (ltN 0 p) (periodic hidden h m p))

def EdgesLaw : Prop :=
  allInfo (fun u => allCodes (fun f => iffP (answers u f) (protects u f)))

def OriginalLaw : Prop :=
  allN (fun m => iffP (shared m) (leN 3 m))

def BitsLaw : Prop :=
  allN (fun b => iffP (shared (scale b)) (leN 2 b))

def KnownLaw : Prop :=
  allHints (fun h => allN (fun m => iffP (may known h m)
    (either (both (leN 2 m) (input h)) (leN 3 m))))

def LostLaw : Prop :=
  allHints (fun h => allN (fun m => iffP (may hidden h m) (both (plain h) (leN 3 m))))

def ForeverLaw : Prop :=
  allN (fun b => given (leN 12 b) (both (eqN (count 14 b) (count 46 1))
    (deny (eqN (count 14 (addN b 1)) (count 46 (addN 1 1))))))

def CycleLaw : Prop :=
  allHints (fun h => allN (fun m => iffP (cycling h m)
    (either (both (cheap h) (leN 3 m)) (both (stable h) (leN 4 m)))))

def EightLaw : Prop :=
  allHints (fun h => given (cheap h) (periodic hidden h 3 8))

def ShortestLaw : Prop :=
  allHints (fun h => allN (fun p => given (periodic hidden h 3 p)
    (given (ltN 0 p) (leN 8 p))))

def OneLaw : Prop :=
  allHints (fun h => iffP (both (may known h 2) (cycling h 3)) (commonRule h))

def GuideLaw : Prop :=
  both (may known special 2) (periodic hidden special 3 8)

def SingleLaw : Prop :=
  allN (fun i => iffP (may known (raw i) 2)
    (either (eqN i 0) (either (eqN i 2) (eqN i 5))))

def ImpossibleLaw : Prop :=
  allN (fun i => allN (fun m => deny (may hidden (raw i) m)))

def TwoLaw : Prop :=
  allLogic (fun g => allN (fun i => allN (fun j => given (leN i j)
    (iffP (someN (fun m => cycling (gate g i j) m))
      (both (eqN i 2) (both (eqN j 5) (parity g)))))))

def UniformLaw : Prop :=
  allN (fun a => allN (fun b => eqN (count (scale a) b) (scale a)))

def EnlargedLaw : Prop :=
  allN (fun m => iffP (enlarged m) (leN 3 m))

def PriceLaw : Prop :=
  allN (fun a => allN (fun m => iffP (price a m) (both (leN 3 a) (leN 3 m))))

def WitnessLaw : Prop :=
  both (plan 3 3 hint dial)
    (allN (fun c => allN (fun b => eqN (dial c (addN b 8)) (dial c b))))

def LimitLaw : Prop :=
  allN (fun p => given (cycle 3 3 p) (given (ltN 0 p) (leN 8 p)))

theorem edges_law : EdgesLaw := by
  exact Signal.criterion

theorem original_law : OriginalLaw := by
  exact Signal.width

theorem bits_law : BitsLaw := by
  intro b
  constructor
  · exact fun H => (Window.Spill.two_bits b).mp (Signal.to_original H)
  · intro B
    have M := (Window.Spill.exact_width _).mp ((Window.Spill.two_bits b).mpr B)
    exact ⟨fun i => i%3,fun i => Nat.lt_of_lt_of_le (Nat.mod_lt i (by decide : 0<3)) M,
      Signal.shared_works⟩

theorem known_law : KnownLaw := by
  exact Signal.known_exact

theorem lost_law : LostLaw := by
  exact Signal.hidden_exact

theorem forever_law : ForeverLaw := by
  exact Signal.tail

theorem cycle_law : CycleLaw := by
  exact Signal.period_price

theorem eight_law : EightLaw := by
  exact fun _ => Signal.quick

theorem shortest_law : ShortestLaw := by
  exact fun _ _ => Signal.Short.least

theorem one_law : OneLaw := by
  exact Signal.both_uses

theorem guide_law : GuideLaw := by
  have C := (Signal.common _).mpr Signal.exact_hint
  exact ⟨Signal.useful C.1,Signal.quick C.2⟩

theorem single_law : SingleLaw := by
  exact Signal.raw_known

theorem impossible_law : ImpossibleLaw := by
  exact Signal.raw_hidden

theorem two_law : TwoLaw := by
  exact Signal.pair_rule

theorem uniform_law : UniformLaw := by
  exact Signal.uniform

theorem enlarged_law : EnlargedLaw := by
  exact Signal.Plus.expanded_iff

theorem price_law : PriceLaw := by
  exact Signal.Plus.bill

theorem witness_law : WitnessLaw := by
  exact ⟨Signal.Plus.reach,Signal.Plus.repeat8⟩

theorem limit_law : LimitLaw := by
  exact fun _ => Signal.Plus.minimum

end Signals

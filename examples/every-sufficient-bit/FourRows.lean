/-!
# Which bit works on the four displayed rows?

Run `lean --run FourRows.lean` in this directory. No external imports.

The observer knows the pair from the list at vertex 1. The hidden value is
whether 5 and 6 are joined. In these four graphs this is also the answer at
vertex 0. OneEdge/Seven.lean proves those facts about the actual graphs.

Try hiding the pair name. How many of the four working encoders survive?
-/
namespace FourRows

abbrev Code := Bool → Bool → Bool

/-- The first argument is the pair (A or B). The second is the hidden edge. -/
def Works (send : Code) : Prop :=
  ∃ read : Code, ∀ pair edge, read pair (send pair edge) = edge

def Separates (send : Code) : Prop := ∀ pair, send pair false ≠ send pair true

theorem works_iff (send : Code) : Works send ↔ Separates send := by
  constructor
  · intro h pair eq
    obtain ⟨read, ok⟩ := h
    have h0 := ok pair false
    rw [eq, ok] at h0
    exact Bool.noConfusion h0
  · intro h
    refine ⟨fun pair msg => msg == send pair true, ?_⟩
    intro pair edge
    cases edge <;> simp [h pair]

/-- Lose the pair name too. One decoder must now handle both pairs blindly. -/
def Blind (send : Code) : Prop :=
  ∃ read : Bool → Bool, ∀ pair edge, read (send pair edge) = edge

theorem blind_iff (send : Code) :
    Blind send ↔ Separates send ∧ ∀ edge, send false edge = send true edge := by
  constructor
  · rintro ⟨read, ok⟩
    have sep := (works_iff send).mp ⟨fun _ => read, ok⟩
    refine ⟨sep, ?_⟩
    intro edge
    have diff : send false edge ≠ send true (!edge) := by
      intro eq
      have h := ok false edge
      rw [eq, ok] at h
      cases edge <;> contradiction
    have two : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
    apply two _ _ _ diff
    cases edge
    · exact sep true
    · exact Ne.symm (sep true)
  · rintro ⟨sep, eq⟩
    obtain ⟨read, ok⟩ := (works_iff send).mpr sep
    refine ⟨read false, ?_⟩
    intro pair edge
    cases pair
    · exact ok false edge
    · rw [← eq, ok]

def allCodes : List Code :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].map fun d =>
    fun pair edge => if pair then (if edge then d else c) else (if edge then b else a)

theorem exhaustive (send : Code) : send ∈ allCodes := by
  have h : ∀ b : Bool, b ∈ [false, true] := by decide
  simp only [allCodes, List.mem_flatMap, List.mem_map]
  refine ⟨_, h (send false false), _, h (send false true), _, h (send true false),
    _, h (send true true), ?_⟩
  funext pair edge
  cases pair <;> cases edge <;> rfl

def word (send : Code) : List Bool :=
  [send false false, send false true, send true false, send true true]

theorem distinct : (allCodes.map word).Nodup := by
  decide

def withPair := allCodes.filter fun send =>
  decide (∀ p : Bool, send p false ≠ send p true)

def sameAcrossPairs (send : Code) : Bool :=
  decide (∀ e : Bool, send false e = send true e)

def withoutPair := withPair.filter sameAcrossPairs

theorem withPair_correct (send : Code) : send ∈ withPair ↔ Works send := by
  simp [withPair, exhaustive, works_iff, Separates]

theorem withoutPair_correct (send : Code) : send ∈ withoutPair ↔ Blind send := by
  simp [withoutPair, withPair_correct, works_iff, sameAcrossPairs, blind_iff]

theorem counts : allCodes.length = 16 ∧ withPair.length = 4 ∧ withoutPair.length = 2 := by
  decide

end FourRows

open FourRows

def main : IO Unit := do
  IO.println "Sent bits in order A open, A joined, B open, B joined"
  for send in withPair do
    let bits := String.ofList ((word send).map fun b => if b then '1' else '0')
    let blind := sameAcrossPairs send
    IO.println (bits ++ (if blind then "   works without the pair name" else "   needs the pair name"))

/-- info: 'FourRows.works_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FourRows.works_iff

/-- info: 'FourRows.blind_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FourRows.blind_iff

/-- info: 'FourRows.exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FourRows.exhaustive

/-- info: 'FourRows.distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms FourRows.distinct

/-- info: 'FourRows.withPair_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FourRows.withPair_correct

/-- info: 'FourRows.withoutPair_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FourRows.withoutPair_correct

/-- info: 'FourRows.counts' does not depend on any axioms -/
#guard_msgs in
#print axioms FourRows.counts

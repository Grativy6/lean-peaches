import Std

/-!
# What can an observation settle?

A history contains the facts. An observation may discard any of them.
The histories admitted by the type are exactly the alternatives under consideration.
These are zero-error statements. There is no probability distribution or efficiency claim.
-/

namespace MissingPeach

variable {H O T A : Type}

/-- One total decoder must be right on every admitted history. -/
def Recovers (view : H → O) (target : H → T) : Prop :=
  ∃ decode : O → T, ∀ h, decode (view h) = target h

/-- Identical observations must have identical answers. The reverse direction
uses classical choice to select representatives, including for infinite types.
The fallback value is used only on observations that cannot occur. -/
theorem recovers_iff [Inhabited T] (view : H → O) (target : H → T) :
    Recovers view target ↔ ∀ h k, view h = view k → target h = target k := by
  constructor
  · rintro ⟨decode, right⟩ h k same
    rw [← right h, ← right k, same]
  · intro consistent
    classical
    refine ⟨fun o => if w : ∃ h, view h = o then target (Classical.choose w)
                      else default, ?_⟩
    intro h
    have w : ∃ k, view k = view h := ⟨h, rfl⟩
    simp only [dif_pos w]
    exact consistent _ h (Classical.choose_spec w)

/-- `none` records that nothing was removed. A `some a` names the removed item. -/
def Detects (view : H → O) (lost : H → Option A) : Prop :=
  Recovers view (fun h => (lost h).isSome)

/-- Uniform identification includes saying when nothing was removed. -/
def Identifies (view : H → O) (lost : H → Option A) : Prop :=
  Recovers view lost

/-- There is no observation shared by an intact and a deletion history. -/
def Separated (view : H → O) (lost : H → Option A) : Prop :=
  ∀ h k a, lost h = none → lost k = some a → view h ≠ view k

/-- The *same* observation is compatible with two distinct missing identities. -/
def Collision (view : H → O) (lost : H → Option A) : Prop :=
  ∃ h k a b, view h = view k ∧ lost h = some a ∧ lost k = some b ∧ a ≠ b

theorem detects_iff (view : H → O) (lost : H → Option A) :
    Detects view lost ↔ Separated view lost := by
  unfold Detects
  rw [recovers_iff]
  constructor
  · intro consistent h k a intact removed same
    have he := consistent h k same
    simp [intact, removed] at he
  · intro sep h k same
    cases eh : lost h <;> cases ek : lost k
    · rfl
    · exact False.elim (sep h k _ eh ek same)
    · exact False.elim (sep k h _ ek eh same.symm)
    · rfl

/-- **Global criterion.** Existence of a perfect detector and failure of every
identifier are equivalent to separation together with a within-deletion collision. -/
theorem detection_gap_iff (view : H → O) (lost : H → Option A) :
    Detects view lost ∧ ¬ Identifies view lost ↔
      Separated view lost ∧ Collision view lost := by
  rw [detects_iff]
  constructor
  · rintro ⟨sep, noId⟩
    refine ⟨sep, ?_⟩
    apply Classical.byContradiction
    intro noPair
    apply noId
    apply (recovers_iff view lost).2
    intro h k same
    cases eh : lost h <;> cases ek : lost k
    · rfl
    · exact False.elim (sep h k _ eh ek same)
    · exact False.elim (sep k h _ ek eh same.symm)
    · rename_i a b
      exact congrArg some (Classical.byContradiction fun ne =>
        noPair ⟨h, k, a, b, same, eh, ek, ne⟩)
  · rintro ⟨sep, h, k, a, b, same, eh, ek, ne⟩
    refine ⟨sep, fun idOK => ne ?_⟩
    have e := (recovers_iff view lost).1 idOK h k same
    rw [eh, ek] at e
    exact Option.some.inj e

/-- Even a decoder promised in advance that a deletion occurred cannot name
the lost item in the collision. No condition on its intact answers is needed. -/
theorem collision_defeats_promised_decoder {view : H → O} {lost : H → Option A}
    (pair : Collision view lost) :
    ¬ ∃ decode : O → A, ∀ h a, lost h = some a → decode (view h) = a := by
  obtain ⟨h, k, a, b, same, eh, ek, ne⟩ := pair
  rintro ⟨decode, ok⟩
  exact ne ((ok h a eh).symm.trans ((congrArg decode same).trans (ok k b ek)))

/-- All answers still compatible with one observation, as a predicate. -/
def Possible (view : H → O) (lost : H → Option A) (o : O) (answer : Option A) : Prop :=
  ∃ h, view h = o ∧ lost h = answer

/-- Local knowledge means a nonempty observation class that forces one value. -/
def Knows (view : H → O) (target : H → T) (o : O) (value : T) : Prop :=
  (∃ h, view h = o) ∧ ∀ h, view h = o → target h = value

/-- **Local criterion.** A single observation certifies a deletion while
leaving its identity undecided iff it excludes intact histories and admits two
different missing items. This need not hold at every other observation. -/
theorem local_gap_iff (view : H → O) (lost : H → Option A) (o : O) :
    Knows view (fun h => (lost h).isSome) o true ∧
      ¬ (∃ a, Knows view lost o (some a)) ↔
    ¬ Possible view lost o none ∧
      ∃ a b, a ≠ b ∧ Possible view lost o (some a) ∧ Possible view lost o (some b) := by
  constructor
  · rintro ⟨⟨⟨h, ho⟩, yes⟩, noName⟩
    have intact : ¬ Possible view lost o none := by
      rintro ⟨k, ko, kn⟩
      have he := yes k ko
      simp [kn] at he
    refine ⟨intact, ?_⟩
    cases eh : lost h with
    | none => exact False.elim (intact ⟨h, ho, eh⟩)
    | some a =>
      apply Classical.byContradiction
      intro noPair
      apply noName
      refine ⟨a, ⟨h, ho⟩, ?_⟩
      intro k ko
      cases ek : lost k with
      | none => exact False.elim (intact ⟨k, ko, ek⟩)
      | some b =>
        apply congrArg some
        exact Classical.byContradiction fun ne =>
          noPair ⟨b, a, ne, ⟨k, ko, ek⟩, ⟨h, ho, eh⟩⟩
  · rintro ⟨intact, a, b, ne, ⟨h, ho, eh⟩, ⟨k, ko, ek⟩⟩
    refine ⟨⟨⟨h, ho⟩, ?_⟩, ?_⟩
    · intro j jo
      cases ej : lost j with
      | none => exact False.elim (intact ⟨j, jo, ej⟩)
      | some => simp [ej]
    · rintro ⟨x, _, named⟩
      exact ne (Option.some.inj (eh.symm.trans ((named h ho).trans
        ((named k ko).symm.trans ek))))

end MissingPeach

import Scopes

/-! Is there an actual omitted edge? The observer may have lost precisely
    the proposed arrow. Every other arrow in a given history is visible.
    Only acyclicity constrains the original. -/
namespace Peach151.Omission
variable {W A : Type} {q : Proposal W A} {s : Scope W} {w : W}

def erase (q : Proposal W A) (r : Rel A) : Rel A :=
  fun x y => r x y ∧ ¬ (x = q.parent ∧ y = q.child)

def Original (q : Proposal W A) (w : W) (r : Rel A) : Prop :=
  Acyclic r ∧ erase q r = q.graph w

def PossibleOmission (q : Proposal W A) (w : W) : Prop :=
  ∃ r, Original q w r ∧ r q.parent q.child

/-- The visible graph itself always explains the blank. -/
theorem absent_original (q : Proposal W A) (w : W) :
    Original q w (q.graph w) ∧ ¬ q.graph w q.parent q.child := by
  refine ⟨⟨q.valid w, ?_⟩, q.absent w⟩
  funext x y
  apply propext
  refine ⟨And.left, fun e => ⟨e, ?_⟩⟩
  rintro ⟨rfl, rfl⟩
  exact q.absent w e

/-- If an original has that edge, every other entry pins it down exactly. -/
theorem reconstruct {r : Rel A} (orig : Original q w r) (e : r q.parent q.child) :
    r = Insert (q.graph w) q.parent q.child := by
  rw [← orig.2]
  funext x y
  apply propext
  constructor
  · intro h
    by_cases here : x = q.parent ∧ y = q.child
    · exact Or.inr here
    · exact Or.inl ⟨h, here⟩
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h.1
    · exact e

/-- A cut is necessary and sufficient for a possible genuine omission. -/
theorem omission_iff_cut : PossibleOmission q w ↔ Separates q w := by
  rw [← fits_iff_cut]
  constructor
  · rintro ⟨r, orig, e⟩
    unfold Fits
    rw [← reconstruct orig e]
    exact orig.1
  · intro fit
    refine ⟨Insert (q.graph w) q.parent q.child, ⟨fit, ?_⟩, Or.inr ⟨rfl,rfl⟩⟩
    funext x y
    apply propext
    constructor
    · rintro ⟨h, away⟩
      exact h.resolve_right away
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact q.absent w h

/-- All admissible originals lack this edge exactly in the blocked case. -/
theorem impossible_iff_blocked :
    (∀ i, s.admits i → ∀ r, Original q i r → ¬ r q.parent q.child) ↔ Blocked q s := by
  constructor
  · intro none i hi fit
    obtain ⟨r, hr, e⟩ := omission_iff_cut.mpr (fits_iff_cut.mp fit)
    exact none i hi r hr e
  · intro no i hi r hr e
    exact no i hi (fits_iff_cut.mpr (omission_iff_cut.mp ⟨r,hr,e⟩))

/-- Even when every row is known, a reader of the erased graph can recover the
    actual hidden truth on every admitted original exactly when it is always no. -/
theorem decoder_iff_blocked :
    (∃ read : W → Prop, ∀ i, s.admits i → ∀ r, Original q i r →
      (read i ↔ r q.parent q.child)) ↔ Blocked q s := by
  rw [← impossible_iff_blocked]
  constructor
  · rintro ⟨read, correct⟩ i hi r hr e
    obtain ⟨base, absent⟩ := absent_original q i
    exact absent ((correct i hi _ base).mp ((correct i hi _ hr).mpr e))
  · intro never
    exact ⟨fun _ => False, fun i hi r hr => ⟨False.elim, never i hi r hr⟩⟩

end Peach151.Omission

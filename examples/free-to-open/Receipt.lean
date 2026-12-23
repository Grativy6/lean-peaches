import Orchard
import Omission

/-! What must a finite visitor keep if a scope can be extended or filtered? -/
namespace Peach151.Receipt
open Orchard
variable {W A : Type}

/-- Two flags record which kinds of histories have actually been supplied.
    Empty input carries neither flag. It gets no verdict. -/
structure Flags where
  fits : Bool
  fails : Bool
  deriving DecidableEq, Repr

def Flags.add (l r : Flags) : Flags :=
  ⟨l.fits || r.fits, l.fails || r.fails⟩

def Flags.answer (r : Flags) : Option Verdict :=
  match r.fits, r.fails with
  | true, true => some .mixed
  | true, false => some .clear
  | false, true => some .blocked
  | false, false => none

def tally (f : W → Bool) (xs : List W) : Flags :=
  ⟨xs.any f, xs.any (fun x => !(f x))⟩

theorem no_rows_no_verdict (f : W → Bool) : (tally f []).answer = none := rfl

theorem append (f : W → Bool) (xs ys : List W) :
    tally f (xs ++ ys) = (tally f xs).add (tally f ys) := by
  simp [tally, Flags.add]

theorem add_idempotent (r : Flags) : r.add r = r := by
  cases r
  simp [Flags.add]

theorem same_after_all_additions (f : W → Bool) (xs ys : List W) :
    (∀ more, (tally f (xs ++ more)).answer = (tally f (ys ++ more)).answer) ↔
      tally f xs = tally f ys := by
  constructor
  · intro all
    have h : (tally f xs).answer = (tally f ys).answer := by simpa using all []
    generalize tally f xs = u, tally f ys = v at *
    obtain ⟨a,b⟩ := u
    obtain ⟨c,d⟩ := v
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
  · intro eq more
    rw [append, append, eq]

theorem tally_correct (q : Proposal W A) (s : Scope W) (xs : List W)
    (covers : ∀ i, s.admits i ↔ i ∈ xs) (f : W → Bool)
    (test : ∀ i, f i = true ↔ Fits q i) (v : Verdict) :
    (tally f xs).answer = some v ↔ Earned q s v := by
  have y : (tally f xs).fits = true ↔ ∃ i, s.admits i ∧ Fits q i := by
    simp only [tally, List.any_eq_true, covers, test]
  have n : (tally f xs).fails = true ↔ ∃ i, s.admits i ∧ ¬ Fits q i := by
    simp only [tally, List.any_eq_true, covers, Bool.not_eq_true',
      show ∀ i, f i = false ↔ ¬ Fits q i from fun i => by rw [← test, Bool.eq_false_iff]]
  obtain ⟨i, hi⟩ := s.live
  have possible : (tally f xs).fits = true ∨ (tally f xs).fails = true := by
    by_cases good : Fits q i
    · exact Or.inl (y.mpr ⟨i, hi, good⟩)
    · exact Or.inr (n.mpr ⟨i, hi, good⟩)
  have c : Clear q s ↔ ¬ (tally f xs).fails = true := by
    rw [n]
    constructor
    · rintro ok ⟨j, a, neg⟩
      exact neg (ok j a)
    · intro h j a
      exact Classical.byContradiction fun hn => h ⟨j, a, hn⟩
  have b : Blocked q s ↔ ¬ (tally f xs).fits = true := by
    rw [y]
    constructor
    · rintro bad ⟨j, a, pos⟩
      exact bad j a pos
    · exact fun h j a pos => h ⟨j, a, pos⟩
  have m : Mixed q s ↔ (tally f xs).fits = true ∧ (tally f xs).fails = true :=
    and_congr y.symm n.symm
  cases v <;> simp only [Earned, c, b, m, Flags.answer] <;>
    cases u : (tally f xs).fits <;> cases z : (tally f xs).fails <;> simp_all

/-- A stronger promise. If readers may isolate any single retained history,
    the exact partition of the rows into outcomes becomes recoverable. -/
theorem all_filters_iff (f g : W → Bool) (xs : List W) :
    (∀ keep : W → Bool,
      (tally f (xs.filter keep)).answer = (tally g (xs.filter keep)).answer) ↔
    ∀ i ∈ xs, f i = g i := by
  classical
  constructor
  · intro all i hi
    let keep := fun j => decide (j = i)
    have eq := all keep
    have pick (k : W → Bool) : (xs.filter keep).any k = k i := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true, keep]
      constructor
      · rintro ⟨_, _, rfl, hk⟩
        exact hk
      · exact fun hk => ⟨i, hi, rfl, hk⟩
    simp only [tally, pick, Flags.answer] at eq
    cases hf : f i <;> cases hg : g i <;> simp_all
  · intro agree keep
    have h (k l : W → Bool) (same : ∀ i ∈ xs, k i = l i) :
        (xs.filter keep).any k = (xs.filter keep).any l := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filter]
      exact exists_congr fun i => and_congr_right fun a => by rw [same i a.1]
    unfold tally
    rw [h f g agree, h (fun x => !f x) (fun x => !g x) (fun i a => by rw [agree i a])]

def canAdd (x : Row) : Bool := !(blocks x)

theorem canAdd_correct (x : Row) : canAdd x = true ↔ Fits ask x := by
  simp [canAdd, fits_iff, ← blocks_iff]

/-- All three outcomes already occur on the one fixed four-link graph. -/
theorem one_bit_fails :
    ¬ ∃ (encode : Row → Bool) (decode : Bool → Verdict), ∀ x, decode (encode x) = readPair x := by
  rintro ⟨e, d, h⟩
  have a : d (e fullSide) = .blocked := h _
  have b : d (e starts) = .clear := h _
  have c : d (e allOn) = .mixed := h _
  generalize e fullSide = u at a
  generalize e starts = v at b
  generalize e allOn = w at c
  cases u <;> cases v <;> cases w <;> grind

end Peach151.Receipt

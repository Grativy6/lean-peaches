import CleanPeaches.Translation.MinimumRows
import Change
import Lean.Util.CollectAxioms

/-! A fixed question about visit one, with travel paid on each step.
The ending of the unfinished history can matter even when its answer
already occurred in the retained records. -/
namespace PrimeWorkshop.Carry
open CleanPeaches.Continuation CleanPeaches.FirstDifferent
open Change TwoVisits

/-- Equivalence for all single destination probes is exactly equivalence
for the final reading after every finite list of shared future stages. -/
theorem future_iff {P A : Type*} (d : Travel P) (xs ys : List (Row P A)) :
    Same d xs ys ↔ ∀ stages : List (List (Tail P)),
      Equivalent Row.paid Row.label (continueWith d xs stages) (continueWith d ys stages) := by
  refine ⟨fun h s => stopping d (continuing d h s),?_⟩
  intro all z b e
  let probe : List (List (Tail P)) := [[⟨z,z,0⟩]]
  have link (rs : List (Row P A)) :
      has Row.paid Row.label (continueWith d rs probe) b e ↔ has (charge d z) Row.label rs b e := by
    simp [has,continueWith,probe,join,extend]
  exact (link xs).symm.trans ((all probe b e).trans (link ys))

def line : Travel ℕ where
  step i j := change (i,j)
  stay := by intro i; simp [change]
  via := by intro a b c; unfold change; omega

theorem positive (i j : ℕ) (h : line.step i j = 0) : i = j := by
  change i - j + (j - i) = 0 at h
  omega

/-- Label is always the first source. The two observations and the sign
triple are held fixed when a list is reduced. -/
def routes (o : Reading) : List (Row ℕ ℕ) :=
  (paths o).map fun p => ⟨p.2,change p,p.1⟩

def all30 := routes (both 30)
def old := keep Row.paid Row.label all30
def ready := trim line all30

theorem counts : all30.length = 8 ∧
    old = [⟨30,0,30⟩,⟨30,9,39⟩] ∧
    ready = [⟨74,35,39⟩,⟨30,9,39⟩,⟨30,0,30⟩] := by decide +kernel

theorem stop_now : Equivalent Row.paid Row.label old all30 :=
  preserves _ _ _

theorem finish_later (stages : List (List (Tail ℕ))) :
    Equivalent Row.paid Row.label (continueWith line all30 stages)
      (continueWith line ready stages) :=
  (future_iff ..).mp (trimmed line all30).2.1 stages

theorem three_required (ys : List (Row ℕ ℕ)) (ok : Same line all30 ys) :
    3 ≤ ys.length := by
  have h := optimal line positive ok
  change ready.length ≤ ys.length at h
  rw [counts.2.2] at h
  exact h

theorem correct_at_74 (b a : ℕ) :
    resolves (charge line 74) Row.label all30 b a ↔ 35 ≤ b ∧ b < 44 ∧ a = 39 := by
  have shortEq : Same line all30 ready := (trimmed ..).2.1
  rw [((equivalent_iff ..).mp (shortEq 74)).2 b a,counts.2.2]
  have two : keep (charge line 74) Row.label
      [⟨74,35,39⟩,⟨30,9,39⟩,⟨30,0,30⟩] =
      ([⟨74,35,39⟩,⟨30,0,30⟩] : List (Row ℕ ℕ)) := by decide +kernel
  exact (window _ _ two (by decide) (by decide) b).2 a

theorem mistaken_at_74 (b a : ℕ) :
    resolves (charge line 74) Row.label old b a ↔ 44 ≤ b ∧ b < 53 ∧ a = 30 := by
  rw [counts.2.1]
  have two : keep (charge line 74) Row.label [⟨30,0,30⟩,⟨30,9,39⟩] =
      ([⟨30,0,30⟩,⟨30,9,39⟩] : List (Row ℕ ℕ)) := by decide +kernel
  exact (window _ _ two (by decide) (by decide) b).2 a

theorem wrong_closure :
    resolves (charge line 74) Row.label old 44 30 ∧
    ¬ resolves (charge line 74) Row.label all30 44 30 := by
  rw [correct_at_74,mistaken_at_74]
  decide

end PrimeWorkshop.Carry

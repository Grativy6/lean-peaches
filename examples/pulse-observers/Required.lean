import MustAsk

/- Read the five cells from low to high. Four possible cuts are
   A | B | C | D | E. B,C are the two ordinary source readings.
   D,E are the single-16 and double-skip readings. -/
noncomputable section
namespace Required
open Skip Tracks Five ProbeTree MustAsk

abbrev A := Cell.fifteen
abbrev B := Cell.big
abbrev C := Cell.small
abbrev D := Cell.sixteen
abbrev E := Cell.both

structure Cuts where
  ab : Bool
  bc : Bool
  cd : Bool
  de : Bool
  deriving DecidableEq

def coarser (b c : Cuts) : Prop :=
  (b.ab = true → c.ab = true) ∧ (b.bc = true → c.bc = true) ∧
  (b.cd = true → c.cd = true) ∧ (b.de = true → c.de = true)

def count (b : Cuts) : Nat := b.ab.toNat+b.bc.toNat+b.cd.toNat+b.de.toNat

def close (b : Cuts) : Cuts :=
  { b with cd := b.cd || (b.bc && b.de) }

def representative : Cell → Mask × Bool
  | .fifteen => (only15,false)
  | .big => (normal,true)
  | .small => (normal,false)
  | .sixteen => (only16,true)
  | .both => (Skip.both,true)

def sample (i : Cell) := quiet (representative i).1 (representative i).2

theorem rep (i : Cell) : cell (representative i).1 (representative i).2 = i := by
  cases i <;> rfl

theorem sample_region (i : Cell) : region i (sample i) := by
  have h := within (quiet_ok (representative i).1 (representative i).2)
  rw [rep] at h
  exact h

variable {α : Type}

def question (f : Cell → α) (m : Mask) (j : Bool) := f (cell m j)

def history (t : ProbeTree.Tree α) (i : Cell) := trail t (sample i)

theorem same_receipt {t : ProbeTree.Tree α} {f : Cell → α} (p : certified (question f) t)
    (i : Cell) : eval t (sample i) = f i := by
  have h := (p _ _ _ (quiet_ok (representative i).1 (representative i).2)).2.2
  rw [question,rep] at h
  exact h

theorem all_paths {t : ProbeTree.Tree α} {f : Cell → α} (p : certified (question f) t)
    {x : ℝ} {m : Mask} {j : Bool} (h : run m j x) :
    trail t x = history t (cell m j) :=
  within_cell p h (quiet_ok _ _) (rep (cell m j)).symm

def shape [DecidableEq α] (f : Cell → α) : Cuts :=
  ⟨decide (f A ≠ f B),decide (f B ≠ f C),decide (f C ≠ f D),decide (f D ≠ f E)⟩

theorem changes {t : ProbeTree.Tree α} {f : Cell → α} (p : certified (question f) t)
    {i j : Cell} (d : f i ≠ f j) : history t i ≠ history t j := by
  intro eq
  exact d ((same_receipt p i).symm.trans ((same_trail t eq).1.trans (same_receipt p j)))

theorem unavoidable [DecidableEq α] {t : ProbeTree.Tree α} {f : Cell → α}
    (p : certified (question f) t) : coarser (close (shape f)) (shape (history t)) := by
  simp only [coarser,close,shape,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨changes p,changes p,?_,changes p⟩
  rintro (h | ⟨l,r⟩)
  · exact changes p h
  · exact extra_bit p l r (quiet_ok normal false) (quiet_ok only16 true)

theorem count_le {b c : Cuts} (p : coarser b c) : count b ≤ count c := by
  have one (x y : Bool) (w : x = true → y = true) : x.toNat ≤ y.toNat := by
    cases x <;> cases y <;> simp_all
  unfold count
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one _ _ p.1)
    (one _ _ p.2.1)) (one _ _ p.2.2.1)) (one _ _ p.2.2.2)

theorem idempotent (b : Cuts) : close (close b) = close b := by
  rcases b with ⟨x,y,z,t⟩
  cases y <;> cases z <;> cases t <;> rfl

theorem fixed_iff [DecidableEq α] (f : Cell → α) :
    Menus.possible (question f) ↔ ((shape f).bc && (shape f).de) = false := by
  have s : stable (question f) := by
    apply (label_stable (question f)).mpr
    exact ⟨f,fun _ _ => rfl⟩
  rw [Menus.classification,and_iff_right s]
  change f B = f C ∨ f D = f E ↔ _
  by_cases a : f B = f C <;> by_cases b : f D = f E <;> simp [shape,a,b]

end Required

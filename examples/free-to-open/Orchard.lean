import Scopes
import Minimum

/-! Four links and one question. Two possible histories per ticket. -/
namespace Peach151.Orchard
open Minimum

inductive Node where
  | child | north | south | parent
  deriving DecidableEq, Repr
open Node

abbrev Row := Bits 4

def edges (w : Row) : Rel Node
  | child, north => w 0 = true
  | north, parent => w 1 = true
  | child, south => w 2 = true
  | south, parent => w 3 = true
  | _, _ => False

def level : Node → Nat
  | child => 0
  | north | south => 1
  | parent => 2

theorem rising {w : Row} {x y : Node} (h : edges w x y) : level x < level y := by
  cases x <;> cases y <;> simp [edges, level] at *

theorem sound (w : Row) : Acyclic (edges w) := by
  intro x y step path
  have back : level y ≤ level x := by
    clear step
    induction path with
    | refl => exact Nat.le_refl _
    | tail _ h ih => exact Nat.le_trans ih (Nat.le_of_lt (rising h))
  exact Nat.not_lt_of_ge back (rising step)

def ask : Proposal Row Node where
  graph := edges
  child := child
  parent := parent
  valid := sound
  absent := fun _ h => h

def closedSet (w : Row) : Node → Prop
  | child => True
  | north => w 0 = true
  | south => w 2 = true
  | parent => False

def blocks (w : Row) := twoPaths (n := 4) (by decide) w

theorem blocks_iff (w : Row) : blocks w = true ↔ Return ask w := by
  change (w 0 && w 1 || w 2 && w 3) = true ↔ Reach (edges w) child parent
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (⟨a,b⟩ | ⟨c,d⟩)
    · exact Reach.tail (reach_step (y := north) a) b
    · exact Reach.tail (reach_step (y := south) c) d
  · intro path
    apply Classical.byContradiction
    intro h
    apply cut_iff.mp _ path
    refine ⟨closedSet w, trivial, id, ?_⟩
    intro x y hx e
    cases x <;> cases y <;> simp [edges, closedSet] at hx e ⊢
    · exact e
    · exact e
    · exact h (.inl ⟨hx,e⟩)
    · exact h (.inr ⟨hx,e⟩)

def pair (x : Row) : Scope Row :=
  ⟨fun i => i = x ∨ i = Minimum.flip x, x, Or.inl rfl⟩

/-- Even exact single-link frequencies agree, with equal weights on the two rows. -/
theorem identical_margins (x : Row) (i : Fin 4) :
    (x i).toNat + (Minimum.flip x i).toNat = 1 := by
  unfold Minimum.flip
  cases x i <;> rfl

def readPair (x : Row) : Verdict :=
  match blocks x, blocks (Minimum.flip x) with
  | true, true => .blocked
  | false, false => .clear
  | _, _ => .mixed

theorem classifier (x : Row) : Earned ask (pair x) (readPair x) := by
  have no (w : Row) (h : blocks w = true) : ¬ Fits ask w :=
    refuses_iff.mpr ((blocks_iff w).mp h)
  have yes (w : Row) (h : blocks w = false) : Fits ask w :=
    fits_iff.mpr (fun ret => Bool.noConfusion (h.symm.trans ((blocks_iff w).mpr ret)))
  unfold readPair
  cases h : blocks x <;> cases k : blocks (Minimum.flip x)
  · change Clear ask (pair x)
    rintro w (rfl | rfl)
    · exact yes _ h
    · exact yes _ k
  · exact ⟨⟨x, .inl rfl, yes _ h⟩, ⟨Minimum.flip x, .inr rfl, no _ k⟩⟩
  · exact ⟨⟨Minimum.flip x, .inr rfl, yes _ k⟩, ⟨x, .inl rfl, no _ h⟩⟩
  · change Blocked ask (pair x)
    rintro w (rfl | rfl)
    · exact no _ h
    · exact no _ k

def fullSide : Row := fun i => decide (i.val < 2)
def starts : Row := fun i => i.val == 0 || i.val == 2
def allOn : Row := fun _ => true

theorem same_links_three_answers :
    Blocked ask (pair fullSide) ∧ Clear ask (pair starts) ∧ Mixed ask (pair allOn) :=
  ⟨classifier fullSide, classifier starts, classifier allOn⟩

def margins (w : Row) : Fin 4 → Nat := fun i => (w i).toNat + (Minimum.flip w i).toNat

theorem no_linkwise_decoder :
    ¬ ∃ d : (Fin 4 → Nat) → Verdict, ∀ x, Earned ask (pair x) (d (margins x)) := by
  rintro ⟨d, ok⟩
  have eq : margins fullSide = margins starts :=
    funext fun i => (identical_margins fullSide i).trans (identical_margins starts i).symm
  have a := ok fullSide
  rw [eq] at a
  have b := ok starts
  obtain ⟨nb, yc, _⟩ := same_links_three_answers
  cases e : d (margins starts) <;> rw [e] at a b
  · exact clear_not_blocked a nb
  · exact clear_not_blocked yc b
  · exact (mixed_iff_neither.mp a).2 nb

/-- A first entry can ask about the very edge that would make it its own ancestor. -/
def entry151 : Proposal Unit Nat where
  graph := fun _ _ _ => False
  parent := 151
  child := 151
  valid := fun _ _ _ h => h.elim
  absent := fun _ h => h

theorem asks_about_itself (s : Scope Unit) : Blocked entry151 s :=
  own_prerequisite rfl s

end Peach151.Orchard

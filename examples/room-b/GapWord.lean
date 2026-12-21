import Flow

/- Binary histories are stored newest gap first so extending a history
   is cons. Dates and the change count have their original meanings.
   [] is turn zero. The display of a word in the notes runs forward. -/
noncomputable section
namespace GapWord
open Pattern Flow

abbrev Word := List Bool

def last : Word → ℕ
  | [] => 0
  | false :: w => last w
  | true :: w => w.length+1

def changes : Word → ℕ
  | [] => 0
  | false :: w => changes w
  | true :: w => changes w+1

def dates : Word → List ℕ
  | [] => []
  | false :: w => dates w
  | true :: w => (w.length+1) :: dates w

def clocks (w : Word) := (last w, changes w)

/-- Retain the count and up to b most recent dates. -/
def agrees (b : ℕ) (u v : Word) :=
  changes u = changes v ∧ (dates u).take b = (dates v).take b

theorem in_range (w : Word) : last w ≤ w.length := by
  induction w with
  | nil => simp [last]
  | cons b w ih =>
    cases b
    · exact ih.trans (Nat.le_succ _)
    exact le_rfl

theorem count_le (w : Word) : changes w ≤ last w := by
  induction w with
  | nil => simp [last,changes]
  | cons b w ih =>
    have := in_range w
    cases b <;> simp [last,changes] <;> omega

theorem first_date (w : Word) :
    (dates w).take 1 = if last w = 0 then [] else [last w] := by
  induction w with
  | nil => simp [dates,last]
  | cons b w ih =>
    cases b
    · exact ih
    simp [dates,last]

theorem one_date (u v : Word) : agrees 1 u v ↔ clocks u = clocks v := by
  rw [agrees,first_date,first_date,clocks,clocks,Prod.mk.injEq]
  split_ifs <;> simp_all <;> tauto

theorem latest {u v : Word} {b : ℕ} (g : agrees (b+1) u v) :
    last u = last v := by
  have h : agrees 1 u v := by
    refine ⟨g.1,?_⟩
    have e := congrArg (List.take 1) g.2
    simpa only [List.take_take,min_eq_left (by omega : 1 ≤ b+1)] using e
  exact congrArg Prod.fst ((one_date _ _).mp h)

def weight (w : Rates) (p : Word) := w p.length (last p)

theorem paid (h : Law w) (p : Word) : 0 ≤ weight w p :=
  h.nonneg _ _ (in_range p)

theorem cylinder (h : Law w) (p : Word) :
    weight w p = weight w (false :: p) + weight w (true :: p) := by
  exact Flow.split h _ _ (in_range p)

theorem root (h : Law w) : weight w [] = 1 := h.start

theorem prefix_positive (h : Law w) (p u : Word) (live : 0 < weight w (u ++ p)) :
    0 < weight w p := by
  induction u with
  | nil => exact live
  | cons b u ih =>
    apply ih
    rw [cylinder h]
    cases b
    · exact add_pos_of_pos_of_nonneg live (paid h _)
    exact add_pos_of_nonneg_of_pos (paid h _) live

end GapWord

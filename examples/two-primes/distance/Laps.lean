import OnTheLine
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq

/-! A common hard input for distance queries. The names are labels for
positions with prescribed residues, not the measured positions. -/

namespace PrimeWorkshop.Green.Laps
open CleanPeaches.FirstDifferent

abbrev Name := Fin 7
abbrev Board := Name → ℕ
abbrev Query := Name × Name

def label : Name → ℕ
  | 0 => 10
  | 1 => 13
  | 2 => 40
  | 3 => 41
  | 4 => 52
  | 5 => 90
  | _ => 94

def gap (f : Board) (x y : Name) := f x - f y + (f y - f x)
def probe (f : Board) (e : Query) := gap f e.1 e.2

def a (f : Board) := gap f 0 1
def b (f : Board) := gap f 5 6
def c (f : Board) := gap f 0 2
def span (f : Board) := gap f 0 6

def Good (f : Board) :=
  f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 ∧ f 4 < f 5 ∧ f 5 < f 6 ∧
  a f < b f ∧ b f < c f ∧ ∀ i, f i % 1463 = label i

instance (f : Board) : Decidable (Good f) := by unfold Good; infer_instance

/-- The reported answer. None means no failure at any number of changes. -/
def firstLoss (f : Board) : Option ℕ :=
  if 2*c f < span f then some (2*(c f - a f) / (b f - a f)) else none

def layout {f : Board} (h : Good f) : Line.Layout where
  span := span f
  a := a f
  b := b f
  c := c f
  extra := [gap f 0 3,gap f 0 4]
  order := h.2.2.2.2.2.2.1.le
  next := h.2.2.2.2.2.2.2.1.le
  different := h.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.1
  space := by
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
    unfold c b span gap
    omega
  inside := by
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> unfold c b span gap <;> omega

theorem meaning {f : Board} (h : Good f) (n : ℕ) :
    Equivalent ((Line.desk (layout h)).fare n) id (Line.desk (layout h)).rows
      [gap f 0 1,gap f 0 5] ↔
      ∀ t, firstLoss f = some t → n < t := by
  have width : Line.right (layout h) = gap f 0 5 := by
    change span f - b f = gap f 0 5
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
    unfold span b gap
    omega
  rw [← width]
  change Equivalent _ _ _ [(layout h).a,Line.right (layout h)] ↔ _
  rw [Line.criterion]
  have less : a f < b f := h.2.2.2.2.2.2.1
  simp only [layout,firstLoss]
  split <;> simp <;> omega

theorem four_suffice (f g : Board)
    (h₁ : probe f (0,1) = probe g (0,1)) (h₂ : probe f (5,6) = probe g (5,6))
    (h₃ : probe f (0,2) = probe g (0,2)) (h₄ : probe f (0,6) = probe g (0,6)) :
    firstLoss f = firstLoss g := by
  unfold firstLoss a b c span
  unfold probe at *
  simp only at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

theorem two_suffice (f g : Board)
    (h₃ : probe f (0,2) = probe g (0,2)) (h₄ : probe f (0,6) = probe g (0,6)) :
    (firstLoss f = none ↔ firstLoss g = none) := by
  have cm : c f = c g := h₃
  have sm : span f = span g := h₄
  simp only [firstLoss,cm,sm]
  split <;> simp

/-- Shift counts 0, 2, 10, 13, 15, 16, 20 in the name order. -/
def lap : Name → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 10
  | 3 => 13
  | 4 => 15
  | 5 => 16
  | _ => 20

def anchor (i : Name) := label i + 1463*lap i

abbrev Cut := Bool × Bool × Bool × Bool

def mark (s : Cut) : Name → Bool
  | 1 => s.1
  | 2 => s.2.1
  | 5 => s.2.2.1
  | 6 => s.2.2.2
  | _ => false

def moved (s : Cut) (i : Name) : ℕ :=
  if mark s i then
    if s.2.2.2 && !s.2.1 then anchor i - 1463 else anchor i + 1463
  else anchor i

def cross (x y : Cut) : Cut :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2.1 ^^ y.2.2.1, x.2.2.2 ^^ y.2.2.2)

def zero : Cut := (false,false,false,false)

theorem anchor_ok : Good anchor ∧ firstLoss anchor = some 8 := by decide +kernel

theorem different : ∀ s : Cut, s ≠ zero →
    Good (moved s) ∧ firstLoss (moved s) ≠ some 8 ∧
    ((s.2.1 || s.2.2.2) → firstLoss (moved s) = none) := by decide +kernel

theorem unchanged : ∀ (s : Cut) (i j : Name), mark s i = mark s j →
    gap (moved s) i j = gap anchor i j := by decide +kernel

private theorem parity : ∀ (x y : Cut) (i : Name),
    mark (cross x y) i = (mark x i ^^ mark y i) := by decide +kernel

private theorem cross_ne : ∀ x y : Cut, x ≠ y → cross x y ≠ zero := by decide +kernel

private theorem matching : ∀ a b c d : Bool,
    (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide

def trace {n : ℕ} (tests : Fin n → Query) (s : Cut) (j : Fin n) :=
  mark s (tests j).1 ^^ mark s (tests j).2

theorem three_fail (tests : Fin 3 → Query) :
    ∃ g : Board, Good g ∧ firstLoss g ≠ firstLoss anchor ∧
      ∀ i, probe g (tests i) = probe anchor (tests i) := by
  have size : Fintype.card (Fin 3 → Bool) < Fintype.card Cut := by
    simp [Cut]
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (trace tests) size
  obtain ⟨h,change,_⟩ := different _ (cross_ne x y ne)
  refine ⟨moved (cross x y),h,fun e => change (e.trans anchor_ok.2),fun i => ?_⟩
  apply unchanged
  rw [parity,parity]
  exact matching _ _ _ _ (congrFun eq i)

def twoBits (s : Bool × Bool) : Cut := (false,s.1,false,s.2)

theorem one_fails (test : Query) : ∃ g : Board, Good g ∧ firstLoss g = none ∧
    probe g test = probe anchor test := by
  let read := fun x : Bool × Bool => mark (twoBits x) test.1 ^^ mark (twoBits x) test.2
  have size : Fintype.card Bool < Fintype.card (Bool × Bool) := by simp
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt read size
  let s := cross (twoBits x) (twoBits y)
  have flags : ∀ a b : Bool × Bool, a ≠ b →
      cross (twoBits a) (twoBits b) ≠ zero ∧
        ((cross (twoBits a) (twoBits b)).2.1 || (cross (twoBits a) (twoBits b)).2.2.2) := by
    decide
  obtain ⟨h,_,none⟩ := different s (flags x y ne).1
  refine ⟨moved s,h,none (flags x y ne).2,?_⟩
  apply unchanged
  unfold s
  rw [parity,parity]
  exact matching _ _ _ _ eq

#print axioms meaning
#print axioms four_suffice
#print axioms two_suffice
#print axioms three_fail
#print axioms one_fails
end PrimeWorkshop.Green.Laps

import Fees10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

-- A lower bound only needs actual single deletions. For the return
-- schedule we also force weight zero at the empty subset.
def possible (z : Prop) (q a b c d : ℕ) := ∃ g : Maker, (z → ∀ i,g i 0=0) ∧
    passes q (g a) 2 ∧ passes q (g b) 4 ∧ passes q (g c) 8 ∧ passes q (g d) 6

def sharp (a b c d n : ℕ) :=
    possible True n a b c d ∧ ∀ q,0<q → possible False q a b c d → n≤q

def turn : ℕ → ℕ
  | 2 => 4 | 4 => 8 | 8 => 6 | 6 => 2
  | 7 => 3 | 3 => 5 | 5 => 9 | 9 => 7
  | n => n

def permute (w : Weights) (x : ℕ) := w (turn x)

theorem rotate_amount (w : Weights) {h : ℕ} (p : phase h) (i : Model) :
    amount (permute w) h i = amount w (turn h) i := by
  rcases p with rfl|rfl|rfl|rfl <;> fin_cases i <;> rfl

theorem turn_small (x : ℕ) (h : x<10) : turn x<10 := by interval_cases x <;> decide

theorem rotate_one {q h : ℕ} {w : Weights} (p : phase h) (e : passes q w (turn h)) :
    passes q (permute w) h := by
  intro i j x y l r t
  rw [rotate_amount w p,rotate_amount w p] at t
  exact e _ _ _ _ (turn_small _ l) (turn_small _ r) t

variable {z : Prop} {q a b c d n : ℕ}
theorem rotate (e : possible z q a b c d) : possible z q b c d a := by
  obtain ⟨g,h,u,v,w,t⟩ := e
  refine ⟨fun i => permute (g i),fun f i => h f i,?_,?_,?_,?_⟩
  · exact rotate_one (by unfold phase;decide : phase 2) v
  · exact rotate_one (by unfold phase;decide : phase 4) w
  · exact rotate_one (by unfold phase;decide : phase 8) t
  · exact rotate_one (by unfold phase;decide : phase 6) u

theorem spin (s : sharp a b c d n) : sharp b c d a n :=
  ⟨rotate s.1,fun q p e => s.2 q p (rotate (rotate (rotate e)))⟩

theorem enough_for {t : Hint} (pos : 0<n) (h : sharp (t 2) (t 4) (t 8) (t 6) n) (l : ℕ) :
    budget t l ↔ n≤l := by
  constructor
  · rintro ⟨q,p,k,g,r⟩
    have u (a : ℕ) (ph : phase a) := needed_phase r ph
    exact (h.2 q p ⟨g,False.elim,u 2 (by unfold phase;decide),u 4 (by unfold phase;decide),
      u 8 (by unfold phase;decide),u 6 (by unfold phase;decide)⟩).trans k
  · intro k
    obtain ⟨g,x,r,s,u,v⟩ := h.1
    refine ⟨n,pos,k,g,enough ?_⟩
    intro i ph
    refine ⟨x trivial _,?_⟩
    rcases ph with rfl|rfl|rfl|rfl <;> assumption
end Window.Digit

import Routes
import Consecutive

namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K Finset

-- Announce the ordinary before/after flag early, and even let it choose
-- the tree. All fifteen live rows must still go through one tree.
def EarlyFlag (d : ℕ) :=
  ∃ plan : Fin 2 → Plan d, ∃ read : Fin 2 → List Bool → ℕ → Prop,
    ∀ n≥15, ∀ t,
      read (flag 14 n) (record (k:=14) (plan (flag 14 n)) n) t ↔ Extra (n+t) 14

theorem flag_lower {d : ℕ} (h : EarlyFlag d) : 8≤d := by
  obtain ⟨plan,read,h⟩ := h
  have ok (i : Fin 15) (t : ℕ) :
      read 1 (observations (plan 1) i) t ↔ Extra (row i+t) 14 := by
    have u := h (row i) (by unfold row;omega) t
    rwa [flag,ite_eq_left (by unfold row;omega : row i≤2*14+1)] at u
  have sep (i j : Fin 15) (lt : i<j)
      (e : observations (plan 1) i=observations (plan 1) j) : False := by
    apply separate (by decide : 0<14)
      (by unfold row;omega : row i<row j) (by unfold row;omega) (halfway 14)
    intro t
    rw [←ok,←ok j,e]
  have u := tree_bound (plan 1) univ (by
    intro i _ j _ eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (sep i j lt eq).elim
    · exact same
    · exact (sep j i gt eq.symm).elim)
  rw [card_univ,Fintype.card_fin] at u
  omega

theorem flag_upper (only : Only 14) : EarlyFlag 8 :=
  ⟨fun _ => eight,fun f p => reader (record (k:=14) eight) 14 p f,
      read_exact only eight_distinguish⟩

-- An early note may always be simulated if the entire public trace is
-- already visible. Its order only matters when the number of reads matters.
theorem early_only {d : ℕ} (h : Early d) : Only 14 := by
  obtain ⟨save,plan,read,ok⟩ := h
  exact (one_private (by decide : 0<14)).mp
    ⟨save,fun line f => read f (walk (plan f) line),ok⟩

theorem better_note : Early 5 ↔ Only 14 := ⟨early_only,five_suffices⟩

end Window.Live

import SeedPrice
import PaceMeaning

/- The arithmetic interpretation comes last. For every initial
   payment in range, the rule runs, and the final gap is exactly
   the first prime strictly after the number of observed turns. -/
namespace LeverLabel
open Lever LeverMotion PaceTrial PaceEngine Pattern
variable {n : ℕ} {w : Rates} {x : ℝ}

theorem exists_run (n0 : 1≤n) (a : 0<x) (b : 2*x≤1) : ∃ v, Runs n x v := by
  obtain ⟨t,u,_⟩ := PaceMeaning.exists_unique n0
  exact ⟨_,forward a b n0 u⟩

theorem last_iff (n0 : 1≤n) (a : 0<x) (b : 2*x≤1) (v : Runs n x w) (j : ℕ) :
    stops w (j+1) ↔ n+1<j+1 ∧ Nat.Prime (j+1) ∧
      ∀ h, n+1<h → Nat.Prime h → j+1≤h := by
  rw [← PaceMeaning.first_iff n0]
  refine ⟨?_,fun h => (result a b n0 h v).1⟩
  intro s
  obtain ⟨t,h,_⟩ := PaceMeaning.exists_unique n0
  have z := (result a b n0 h v).1
  rcases lt_trichotomy t j with l|l|l
  · exact (s.1.ne' (z.2 j l)).elim
  · rwa [← l]
  exact (z.1.ne' (s.2 t l)).elim

end LeverLabel

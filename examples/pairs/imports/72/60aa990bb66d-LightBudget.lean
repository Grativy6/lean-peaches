import LowCheck
import Mathlib.Tactic.FinCases
namespace Beyond
open Window.K Window.Warning
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536

def batch (i : ℕ) :=
  let k := 32*i+2
  rows (min 32 (958-k)) k (along (2*k+2) k)

theorem finished (j : Fin 30) : batch j.val = true := by
  fin_cases j <;> decide +kernel

theorem thirty {k n : ℕ} (p : 2≤k) (b : k<958) (l : 2*k+1<n) (h : n≤limit k) :
    visible 30 (ways n k) := by
  have ok := finished ⟨(k-2)/32,by omega⟩
  dsimp only [batch] at ok
  rw [along_exact] at ok
  exact scan ok k n (by omega) (by omega) l h

def reads (w : ℕ) :=
  ∀ k n,2≤k → k<958 → 2*k+1<n → n≤limit k → visible w (ways n k)

theorem optimal : reads 30 ∧ ∀ w,reads w → 30≤w := by
  refine ⟨fun _ _ => thirty,?_⟩
  intro w h
  by_contra! low
  exact witness w low (h 503 1239 (by decide) (by decide) (by decide) (by unfold limit;decide))

end Beyond

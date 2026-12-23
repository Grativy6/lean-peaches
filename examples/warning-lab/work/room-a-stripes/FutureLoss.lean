import DegreeParity
import ExactSplit

noncomputable section
namespace Stripes.Frequency
open Density Parity Window.Settling

variable {k a d q : ℕ}

/-- New losses after a frontier require either a surviving high symbol
    there or a later promotion from an index-two parent. -/
def Seed (k a d : ℕ) : Prop :=
  a < 2^d ∧ symbol k a d = 2 ∧ symbol k a (d+1) = 0

theorem positive_right (lo : a < 2^d) (past : 4 ≤ d) (k : ℕ) :
    0 < symbol k (a+2^d) (d+1) := by
  by_contra! bad
  have small : a+2^d < 2^(d+1) := by rw [pow_succ];omega
  have weak := (symbol_zero small).mp (Nat.eq_zero_of_le_zero bad)
  have h := weak_low small weak
  have := past_tri past
  omega

theorem seed_small (h : Seed k a d) :
    a ≤ k ∧ a ≤ (d+1)*(Nat.log 2 a+1) :=
  symbol_small (by have := h.1;rw [pow_succ];omega) h.2.2

theorem last_two (start : 4 ≤ q) (low : a < 2^d) (after : q ≤ d)
    (cap : symbol k a d ≤ 2) (safe : ¬ Seed k a d) :
    symbol k a (d+1) ≤ 2 ∧ symbol k (a+2^d) (d+1) ≤ 2 ∧
    loss (cleared k) a d=0 := by
  have right := positive_right low (start.trans after) k
  have weak : symbol k a d = 2 → 0 < symbol k a (d+1) := by
    intro hit
    by_contra! bad
    exact safe ⟨low,hit,Nat.eq_zero_of_le_zero bad⟩
  have flow := symbol_balance k low
  have step := loss_zero_or_two_le (cleared k) a d
  dsimp only at step
  unfold size disk at flow
  unfold loss
  omega

/-- Covers all deeper nodes without any simplicity premise or
    numerical upper bound on the allowance. -/
theorem later_gate (start : 4 ≤ q) (low : a < 2^d) (after : q ≤ d)
    (hit : 0 < loss (cleared k) a d) :
    (∃ b < 2^q, 3 ≤ symbol k b q) ∨
      ∃ i b, q ≤ i ∧ i ≤ d ∧ Seed k b i := by
  by_contra! bad
  have safe (i b : ℕ) (ge : q ≤ i) (le : i ≤ d) : ¬ Seed k b i := bad.2 i b ge le
  have go (i : ℕ) (ge : q ≤ i) (le : i ≤ d) :
      ∀ b < 2^i, symbol k b i ≤ 2 := by
    induction i,ge using Nat.le_induction with
    | base =>
      intro b small
      have h := bad.1 b small
      omega
    | succ i base ih =>
      intro b small
      rw [pow_succ] at small
      have old := ih (by omega)
      by_cases side : b < 2^i
      · exact (last_two start side base (old b side) (safe _ _ base (by omega))).1
      · have t : b-2^i < 2^i := by omega
        have e := (last_two start t base (old _ t) (safe _ _ base (by omega))).2.1
        rwa [Nat.sub_add_cancel (by omega : 2^i ≤ b)] at e
  have result := last_two start low after (go _ after le_rfl _ low) (safe _ _ after le_rfl)
  omega

end Stripes.Frequency

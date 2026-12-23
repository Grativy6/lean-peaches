import FutureLoss
import FiniteCriterion

noncomputable section
namespace Stripes.Frequency
open Density Window.Settling Phase

variable {k N a d n : ℕ}

/-- Only seeds at these large addresses could disturb the calculation. -/
def Guarded (k N : ℕ) : Prop :=
  ∀ i b, i < N → 2^50 ≤ b → ¬Seed k b i

def Quiet (k a d : ℕ) : Prop :=
  symbol k a d ≤ 2 ∧ (a < 2^50 → symbol k a d ≤ 1)

theorem seed_depth (h : Seed k a d) (large : 2^50 ≤ a) :
    22076468761620 ≤ d := by
  have rate (r : ℕ) (ge : 50 ≤ r) : 22076468761620*(r+1) < 2^r := by
    induction r,ge using Nat.le_induction with
    | base => decide
    | succ r _ ih => rw [pow_succ];omega
  have room := rate _ (Nat.le_log_of_pow_le (by decide) large)
  have bound := Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  have need := (seed_small h).2
  by_contra! bad
  have := Nat.mul_le_mul_right (Nat.log 2 a+1)
    (show d+1 ≤ 22076468761620 by omega)
  omega

theorem before_large (k N : ℕ) (endAt : N ≤ 22076468761620) : Guarded k N := by
  intro i b lt big seed
  have := seed_depth seed big
  omega

theorem quiet_step (guarded : Guarded k N) (lo : a < 2^d) (wide : 50 ≤ d)
    (lt : d < N) (q : Quiet k a d) :
    loss (cleared k) a d=0 ∧ Quiet k a (d+1) ∧ Quiet k (a+2^d) (d+1) := by
  have safe : ¬Seed k a d := by
    by_cases small : a < 2^50
    · intro seed
      have := q.2 small
      rw [seed.2.1] at this
      omega
    · exact guarded _ _ lt (by omega)
  obtain ⟨l,r,z⟩ := last_two (by decide : 4 ≤ 50) lo wide q.1 safe
  have flow := symbol_balance k lo
  have right := positive_right lo (by omega) k
  have le : size k a (d+1) + size k (a+2^d) (d+1) ≤ size k a d := Stripes.split _ _ _
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  exact ⟨z,⟨l,fun low => by have := q.2 low;omega⟩,r,fun low => by omega⟩

theorem quiet_loss (guarded : Guarded k N) (lo : a < 2^d) (wide : 50 ≤ d)
    (q : Quiet k a d) (endAt : d+n ≤ N) :
    lost (cleared k) a d n=0 := by
  induction n generalizing d a with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z,l,r⟩ := quiet_step guarded lo wide (by omega) q
    rw [lost,z,ih (by rw [pow_succ];omega) (by omega) l (by omega),
        ih (by rw [pow_succ];omega) (by omega) r (by omega)]

theorem lost_mono (k a d : ℕ) (le : n ≤ N) :
    lost (cleared k) a d n ≤ lost (cleared k) a d N := by
  induction n generalizing a d N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [lost,lost]
      exact Nat.add_le_add (Nat.add_le_add_left (ih _ _ (by omega)) _) (ih _ _ (by omega))

end Stripes.Frequency

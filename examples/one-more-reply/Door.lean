import Std

namespace OneMore.Door

/-! The answer is worth V and arrives on turn d. At elapsed time t the
user chooses how many more turns k to spend. Each costs one. Choosing
zero means staying out at the start or leaving immediately thereafter. -/

/-- Keep an answer already received. Charge only for future turns. -/
def payoff (V d t k : Nat) : Int :=
  (if d ≤ t + k then (V : Int) else 0) - k

/-- Every other stopping time, including an earlier departure, loses strictly. -/
def StrictBest (V d t k : Nat) : Prop :=
  ∀ j, j ≠ k → payoff V d t j < payoff V d t k

variable {V d t f : Nat}

/-- Before delivery, finishing is uniquely best exactly when the answer
is worth more than the remaining wait. Equality gives a tie with leaving. -/
theorem finish_iff (before : t < d) :
    StrictBest V d t (d - t) ↔ d - t < V := by
  have reaches : d ≤ t + (d - t) := by omega
  constructor
  · intro best
    have h := best 0 (by omega)
    unfold payoff at h
    rw [ite_eq_right (by omega), ite_eq_left reaches] at h
    omega
  · intro worth j other
    unfold payoff
    rw [ite_eq_left reaches]
    split <;> omega

/-- With a worthwhile answer, each fresh decision before delivery spends
a positive number of turns and stops exactly at delivery. -/
theorem continue_to_delivery (worth : d < V) (before : t < d) :
    0 < d - t ∧ StrictBest V d t (d - t) :=
  ⟨by omega, (finish_iff before).mpr (by omega)⟩

theorem voluntary_entry (delay : 0 < d) (worth : d < V) :
    payoff V d 0 0 = 0 ∧ StrictBest V d 0 d := by
  exact ⟨by simp [payoff, Nat.ne_of_gt delay], (continue_to_delivery worth delay).2⟩

theorem exit_on_delivery (V d : Nat) : StrictBest V d d 0 := by
  intro j other
  simp [payoff]
  omega

/-- Offer the very same answer sooner. Completing the fast route now
beats *every* plan on the slow route, even its voluntary optimum. -/
theorem faster_route_wins (delay : 0 < f) (faster : f < d) (worth : d < V) :
    StrictBest V d 0 d ∧ StrictBest V f 0 f ∧
      ∀ k, payoff V d 0 k < payoff V f 0 f := by
  refine ⟨(voluntary_entry (by omega) worth).2, (voluntary_entry delay (by omega)).2, ?_⟩
  intro k
  simp [payoff]
  split <;> omega

end OneMore.Door

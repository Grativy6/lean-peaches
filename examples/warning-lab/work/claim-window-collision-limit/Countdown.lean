import Std

-- BreakIt.lean · Christopher D. Pang with Hearthline · 22 December 2026
-- Only BreakIt.Rank. One binder type made explicit for 4.37. See rank.py.

namespace BreakIt.Rank

/-!
## How many more moves?

A move may be any declared relation on states. A walk may revisit a state
and may stop early. A budget limits every possible walk. The smallest
valid countdown at a state is exactly the length of a longest walk from it.
-/

variable {S : Type u} {step : S → S → Prop} {s t start : S} {n B : Nat} {r : S → Nat}

noncomputable def Walk (step : S → S → Prop) (s : S) : Nat → Prop
  | 0 => True
  | n + 1 => ∃ t, step s t ∧ Walk step t n

def Falls (step : S → S → Prop) (r : S → Nat) : Prop :=
  ∀ s t, step s t → r t < r s

theorem length_le (h : Falls step r) (w : Walk step s n) : n ≤ r s := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨t,move,tail⟩ := w
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih tail) (h s t move))

/-- Select the largest achievable length up to the stated ceiling.
    Existence of walks can be undecidable for arbitrary relations. -/
noncomputable def longest (step : S → S → Prop) (B : Nat) (s : S) : Nat := by
  classical
  exact Nat.rec 0 (fun i old => if Walk step s (i + 1) then i + 1 else old) B

theorem longest_spec (bound : ∀ n, Walk step s n → n ≤ B) :
    Walk step s (longest step B s) ∧ ∀ n, Walk step s n → n ≤ longest step B s := by
  induction B with
  | zero => exact ⟨True.intro, bound⟩
  | succ b ih =>
    by_cases hit : Walk step s (b + 1)
    · have eq : longest step (b+1) s = b+1 := by simp [longest,hit]
      rw [eq]
      exact ⟨hit,bound⟩
    · have eq : longest step (b+1) s = longest step b s := by simp [longest,hit]
      rw [eq]
      apply ih
      intro n w
      have ne : n ≠ b+1 := fun e => hit (e ▸ w)
      have := bound n w
      omega

theorem longest_falls (bound : ∀ s n, Walk step s n → n ≤ B) :
    Falls step (longest step B) := by
  intro s t move
  exact (longest_spec (bound s)).2 (longest step B t + 1)
    ⟨t,move,(longest_spec (bound t)).1⟩

theorem longest_le (bound : ∀ n, Walk step s n → n ≤ B) (h : Falls step r) :
    longest step B s ≤ r s :=
  length_le h (longest_spec bound).1

theorem budget_iff (step : S → S → Prop) (B : Nat) :
    (∀ s n, Walk step s n → n ≤ B) ↔ ∃ r : S → Nat, Falls step r ∧ ∀ s, r s ≤ B := by
  constructor
  · intro bound
    exact ⟨longest step B, longest_falls bound,
      fun s => bound s _ (longest_spec (bound s)).1⟩
  · rintro ⟨f,falls,cap⟩ s n w
    exact Nat.le_trans (length_le falls w) (cap s)

/-- A fixed starting state needs a countdown only where the rules can take it. -/
inductive Reaches (step : S → S → Prop) (start : S) : S → Prop where
  | here : Reaches step start start
  | more {s t : S} : Reaches step start s → step s t → Reaches step start t

def FallsFrom (step : S → S → Prop) (start : S) (r : S → Nat) : Prop :=
  ∀ s t, Reaches step start s → step s t → r t < r s

theorem length_le_from (h : FallsFrom step start r)
    (reach : Reaches step start s) (w : Walk step s n) : n ≤ r s := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨t,move,tail⟩ := w
    exact Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (ih (reach.more move) tail) (h s t reach move))

theorem reached_bound (bound : ∀ n, Walk step start n → n ≤ B)
    (reach : Reaches step start s) : ∀ n, Walk step s n → n ≤ B := by
  induction reach with
  | here => exact bound
  | more prior move ih =>
    intro n w
    exact Nat.le_trans (Nat.le_succ _) (ih (n+1) ⟨_,move,w⟩)

theorem longest_falls_from (bound : ∀ n, Walk step start n → n ≤ B) :
    FallsFrom step start (longest step B) := by
  intro s t reach move
  exact (longest_spec (reached_bound bound reach)).2 (longest step B t + 1)
    ⟨t,move,(longest_spec (reached_bound bound (reach.more move))).1⟩

theorem longest_le_from (bound : ∀ n, Walk step start n → n ≤ B)
    (h : FallsFrom step start r) (reach : Reaches step start s) :
    longest step B s ≤ r s :=
  length_le_from h reach (longest_spec (reached_bound bound reach)).1

theorem local_budget_iff (step : S → S → Prop) (start : S) (B : Nat) :
    (∀ n, Walk step start n → n ≤ B) ↔
      ∃ r : S → Nat, FallsFrom step start r ∧ r start ≤ B := by
  constructor
  · intro bound
    exact ⟨longest step B, longest_falls_from bound, bound _ (longest_spec bound).1⟩
  · rintro ⟨f,falls,cap⟩ n w
    exact Nat.le_trans (length_le_from falls .here w) cap

end BreakIt.Rank

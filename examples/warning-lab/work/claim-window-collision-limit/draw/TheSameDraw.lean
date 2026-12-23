import Std

/-!
# The Same Draw
Christopher D. Pang with Hearthline · 22 December 2026
Workshop 47 · A follow-up to Chain or Cut.

What can we learn by keeping the prefix and the sampling draw fixed?

Toy model. Two outcomes. N equally likely integer draws, 0 through N-1.
A threshold p in [0,N] gives the first outcome on exactly p draws.
Compare two hypothetical runs with thresholds p and q at the same prefix.
For example, p can come from a reference run and q from a controlled
retraining branch which omitted a source. The numbers below are invented.

If both thresholds are recorded, compare them directly. The audit below
instead studies a reader who sees only the outcomes on a set of test draws.
The reader chooses each listed draw as a probe.

Lean proves deterministic statements about these measurements. Establishing
that the source is the only changed input is a separate experiment.
-/

namespace TheSameDraw

def pick (p d : Nat) : Bool := decide (d < p)

/-- Exactly the draws between the two thresholds change their outcome. -/
theorem flip_iff (p q d : Nat) :
    pick p d ≠ pick q d ↔ min p q ≤ d ∧ d < max p q := by
  rw [Ne, Bool.eq_iff_iff]
  simp only [pick, decide_eq_true_eq]
  omega

/-- At 60% and 80% the same draw can hide the difference.
    A draw inside the interval exposes it. -/
theorem same_word_different_odds :
    pick 60 42 = pick 80 42 ∧ pick 60 70 ≠ pick 80 70 := by decide

/-- Only the outputs on the chosen valid draws are compared. -/
def MatchOn (N : Nat) (probe : Nat → Prop) (p q : Nat) : Prop :=
  ∀ d, d < N → probe d → pick p d = pick q d

/-- Given one known reference threshold p, can this test set detect
    every change to p? -/
def Checks (N p : Nat) (probe : Nat → Prop) : Prop :=
  ∀ q, q ≤ N → MatchOn N probe p q → q = p

/-- The exact probes for a known reference. Both neighbours are mandatory
    in the interior, only one at an endpoint. No probes when N = 0. -/
theorem boundary_iff {N p : Nat} (valid : p ≤ N) (probe : Nat → Prop) :
    Checks N p probe ↔
    (0 < p → probe (p - 1)) ∧ (p < N → probe p) := by
  constructor
  · intro checks
    constructor
    · intro positive
      apply Classical.byContradiction
      intro absent
      have same : MatchOn N probe p (p - 1) := by
        intro d _ test
        apply Classical.byContradiction
        intro different
        have window := (flip_iff ..).mp different
        exact absent ((show d = p - 1 by omega) ▸ test)
      have eq := checks (p - 1) (by omega) same
      omega
    · intro room
      apply Classical.byContradiction
      intro absent
      have same : MatchOn N probe p (p + 1) := by
        intro d _ test
        apply Classical.byContradiction
        intro different
        have window := (flip_iff ..).mp different
        exact absent ((show d = p by omega) ▸ test)
      have eq := checks (p + 1) room same
      omega
  · rintro ⟨left, right⟩ q bound same
    by_cases smaller : q < p
    · have eq := same (p - 1) (by omega) (left (by omega))
      exact ((flip_iff p q (p - 1)).mpr (by omega) eq).elim
    by_cases larger : p < q
    · have eq := same p (by omega) (right (by omega))
      exact ((flip_iff p q p).mpr (by omega) eq).elim
    omega

/-- If the set must be chosen before either threshold is known, every
    possible draw must be tested to distinguish arbitrary thresholds. -/
theorem universal_iff (N : Nat) (probe : Nat → Prop) :
    (∀ p, p ≤ N → Checks N p probe) ↔ ∀ d, d < N → probe d := by
  constructor
  · intro all d hd
    exact ((boundary_iff (Nat.le_of_lt hd) probe).mp
      (all d (Nat.le_of_lt hd))).2 hd
  · intro all p hp
    exact (boundary_iff hp probe).mpr
      ⟨fun _ => all _ (by omega), fun h => all _ h⟩

theorem sixty (probe : Nat → Prop) :
    Checks 100 60 probe ↔ probe 59 ∧ probe 60 := by
  rw [boundary_iff (by decide : 60 ≤ 100)]
  simp

/-- Another limit of a single comparison. If a second source can give
    the same answer, removing the first may have no visible effect.
    The first still matters in another context. -/
theorem redundant_source :
    (true || true) = (false || true) ∧
    (true || false) ≠ (false || false) := by decide

end TheSameDraw

import BlindReview

/-!
# A common statement for the two proof assistants

The leader is i and the predecessor of the follower block is j.
The shared protocol uses natural numbers with explicit bounds. The two
directions of the bridge transport each observer's code and the checker.
-/

namespace ReviewBridge

open BlindReview

/-- The leader occupies a follower seat, possibly across the end of the ring. -/
def Hits (n r i j : Nat) : Prop :=
  ∃ d, 1 ≤ d ∧ d < r ∧ (j+d = i ∨ j+d = n+i)

/-- The observers each send one bounded label. Only feasible pairs are tested. -/
def Protocol (n r u v : Nat) : Prop :=
  ∃ (a b : Nat → Nat) (check : Nat → Nat → Bool),
    (∀ i, i < n → a i < u) ∧
    (∀ j, j < n → b j < v) ∧
    (∀ i j, i < n → j < n → ¬ Hits n r i j →
      (check (a i) (b j) = true ↔ i = j))

/-- Since d < r ≤ n, an offset can wrap around the ring at most once. -/
theorem possible_iff {n r : Nat} (hn : r ≤ n) (i j : Fin n) :
    Possible r i j ↔ ¬ Hits n r i.val j.val := by
  unfold Possible steps
  rw [Fin.ext_iff]
  split
  · constructor
    · rintro h ⟨d, hd, hr, eq⟩
      omega
    · intro h
      by_cases e : i.val = j.val
      · exact .inl e
      right
      apply Nat.le_of_not_lt
      intro lt
      exact h ⟨i.val - j.val, by omega, lt, .inl (by omega)⟩
  · constructor
    · rintro h ⟨d, hd, hr, eq⟩
      omega
    · intro h
      right
      apply Nat.le_of_not_lt
      intro lt
      exact h ⟨n + i.val - j.val, by omega, lt, .inr (by omega)⟩

/-- Off-domain values are immaterial. These extensions also allow empty alphabets. -/
def extendCode {n m : Nat} (a : Fin n → Fin m) (i : Nat) : Nat :=
  if hi : i < n then (a ⟨i, hi⟩).val else 0

def extendCheck {u v : Nat} (check : Fin u → Fin v → Bool) (x y : Nat) : Bool :=
  if hx : x < u then
    if hy : y < v then check ⟨x, hx⟩ ⟨y, hy⟩ else false
  else false

/-- Extension and restriction preserve the answer on every feasible pair. -/
theorem canReview_iff {n r u v : Nat} (hn : r ≤ n) :
    CanReview n r u v ↔ Protocol n r u v := by
  constructor
  · rintro ⟨a, b, check, ok⟩
    refine ⟨extendCode a, extendCode b, extendCheck check, ?_, ?_, ?_⟩
    · intro i hi
      simpa only [extendCode, dite_eq_left hi] using (a ⟨i, hi⟩).isLt
    · intro j hj
      simpa only [extendCode, dite_eq_left hj] using (b ⟨j, hj⟩).isLt
    · intro i j hi hj miss
      have p := (possible_iff hn ⟨i, hi⟩ ⟨j, hj⟩).mpr miss
      simpa only [extendCode, extendCheck, dite_eq_left hi, dite_eq_left hj,
        dite_eq_left (a ⟨i, hi⟩).isLt, dite_eq_left (b ⟨j, hj⟩).isLt, Fin.ext_iff]
        using ok ⟨i, hi⟩ ⟨j, hj⟩ p
  · rintro ⟨a, b, check, ha, hb, ok⟩
    refine ⟨fun i => ⟨a i.val, ha i.val i.isLt⟩, fun j => ⟨b j.val, hb j.val j.isLt⟩,
      fun x y => check x.val y.val, ?_⟩
    intro i j p
    exact (ok i.val j.val i.isLt j.isLt ((possible_iff hn i j).mp p)).trans Fin.ext_iff.symm

/-- Each observer's alphabet must separately cover all n starts. -/
theorem capacity_iff {n r u v : Nat} (hr : 2 ≤ r) (hn : r ≤ n) :
    Protocol n r u v ↔ n ≤ u * (n / (n+1-r)) ∧ n ≤ v * (n / (n+1-r)) := by
  rw [← canReview_iff hn, review_iff hr hn, enough_labels hr hn, enough_labels hr hn]

end ReviewBridge

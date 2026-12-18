/- Two questions, six beats. Lean 4, standard library only.
   Positions start at zero. The count includes the current integer. -/
import Std

namespace SixBeats

/-- Direct trial division by every integer d with 2 ≤ d < n. -/
def prime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

def count : Nat → Nat
  | 0 => 0
  | n+1 => count n + if prime (n+1) then 1 else 0

theorem advance (n : Nat) :
    count (n+1) = count n + if prime (n+1) then 1 else 0 := rfl

def beat (n : Nat) := (prime n, prime (count n))

def bar (n : Nat) :=
  [beat n, beat (n+1), beat (n+2), beat (n+3), beat (n+4), beat (n+5)]

def motif : List (Bool × Bool) :=
  [(true,true), (false,true), (true,false),
   (false,false), (false,false), (false,false)]

/-- Each copy opens on a prime with prime count and adds just one more prime. -/
theorem shape (n : Nat) (h : bar n = motif) :
    prime n = true ∧ prime (count n) = true ∧ count (n+5) = count n + 1 := by
  simp only [bar, motif, beat, List.cons.injEq, Prod.mk.injEq, and_true] at h
  obtain ⟨⟨a,b⟩, ⟨c,_⟩, ⟨d,_⟩, ⟨e,_⟩, ⟨f,_⟩, g,_⟩ := h
  refine ⟨a, b, ?_⟩
  simp [advance, c, d, e, f, g]

theorem step (n : Nat) (h : bar n = motif) (j : bar (n+6) = motif) :
    count (n+6) = count n + 2 := by
  rw [advance (n+5), (shape n h).2.2, (shape _ j).1]
  rfl

theorem mod_three (n : Nat) (h : prime n = true) :
    2 ≤ n ∧ (n % 3 = 0 → n = 3) := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
             List.mem_range] at h
  have atThree := h.2 3
  omega

/-- With a stride of two, three prime counts force the starting count. -/
theorem rank_lock (k : Nat) (a : prime k = true) (b : prime (k+2) = true)
    (c : prime (k+4) = true) : k = 3 := by
  have h₁ := mod_three _ a
  have h₂ := mod_three _ b
  have h₃ := mod_three _ c
  omega

theorem monotone {i j : Nat} (h : i ≤ j) : count i ≤ count j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [advance]; omega

theorem only_five (n : Nat) (hn : prime n = true) (hc : count n = 3) : n = 5 := by
  have lo : 5 ≤ n := by
    apply Classical.byContradiction
    intro h
    have le := monotone (i := n) (j := 4) (by omega)
    have e : count 4 = 2 := by decide
    omega
  have hi : n < 7 := by
    apply Classical.byContradiction
    intro h
    have le := monotone (i := 7) (j := n) (by omega)
    have e : count 7 = 4 := by decide
    omega
  have ne : n ≠ 6 := by
    intro he
    subst n
    exact (by decide : prime 6 ≠ true) hn
  omega

/-- The three consecutive copies are unique among all natural starting positions. -/
theorem three_copies_iff (n : Nat) :
    (bar n = motif ∧ bar (n+6) = motif ∧ bar (n+12) = motif) ↔ n = 5 := by
  constructor
  · rintro ⟨a,b,c⟩
    have u := step n a b
    have v : count (n+12) = count (n+6) + 2 := step (n+6) b c
    have h := (shape _ b).2.1
    have j := (shape _ c).2.1
    rw [u] at h
    rw [v, u] at j
    exact only_five n (shape n a).1 (rank_lock (count n) (shape n a).2.1 h j)
  · rintro rfl
    decide

theorem fourth_impossible (n : Nat) (a : bar n = motif)
    (b : bar (n+6) = motif) (c : bar (n+12) = motif) : bar (n+18) ≠ motif := by
  have h := (three_copies_iff n).mp ⟨a,b,c⟩
  subst n
  decide

/-- Rank primality diverges at 23. Ordinary primality diverges at 25. -/
theorem first_change :
    beat 17 = (true,true) ∧ beat 23 = (true,false) ∧ count 23 = 9 ∧
    prime 17 = prime 23 ∧ prime 18 = prime 24 ∧ prime 19 ≠ prime 25 := by decide
end SixBeats

#print axioms SixBeats.three_copies_iff
#print axioms SixBeats.fourth_impossible
#print axioms SixBeats.first_change

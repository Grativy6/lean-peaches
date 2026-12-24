import Encore

/-! The room voted yes. Suppose we have an exact matched control available
    for one additional observation. At any point the observer may choose it
    or another work test. No ordinary interview guarantees such an oracle. -/
namespace Peaches.Joint
open Hearing Live Verdict Encore

variable {n a b k : Nat} {s : Log n}

/-- Before the control, zero moves suffice only on an unreachable branch.
    Retrieving the control reveals the pitch effect in either outcome.
    The remaining work problem is identical in both branches. -/
def Await (a b : Nat) (s : Log n) : Nat → Prop
  | 0 => ¬Coherent a b s
  | k+1 => Can a b s k ∨
      ∃ i, Await a b (pass s i) k ∧ Await a b (miss s i) k

theorem control_leaves_the_work (real : Coherent a b s) (v : Bool) :
    KnowBoth a b s ⟨some v, some true⟩ ↔ ¬ Both a b s := by
  refine ⟨?_, fun h => one_more_bit real h v⟩
  intro knows live
  obtain ⟨_, decision, _⟩ := (both_iff _).mp knows
  obtain ⟨cap,i,h⟩ := two_worlds.mp live
  exact decision.elim (Nat.not_lt.mpr cap) (fun all => Nat.not_lt.mpr h (all i))

/-- Delaying the silent control, even to a different depth on every path,
    cannot make it cheaper. -/
theorem add_one : Await a b s (k+1) ↔ Can a b s k := by
  induction k generalizing s with
  | zero =>
    rw [Await]
    refine ⟨?_,Or.inl⟩
    rintro (work | ⟨i,hp,_⟩)
    · exact work
    · rw [Can]
      intro both
      have cap := (two_worlds.mp both).1
      exact hp ⟨_,fits_all.mpr cap⟩
  | succ k ih =>
    rw [Await]
    refine ⟨?_,Or.inl⟩
    rintro (work | ⟨i,hp,hn⟩)
    · exact work
    · rw [Can]
      exact Or.inr ⟨i,(ih).mp hp,(ih).mp hn⟩

open scoped Classical

theorem exact_joint (real : Coherent a b s) :
    Await a b s k ↔ 1 + (if _ : Both a b s then remaining a b s else 0) ≤ k := by
  classical
  cases k with
  | zero =>
    rw [Await]
    simp [real]
  | succ k =>
    rw [add_one, cost_iff]
    by_cases live : Both a b s
    · simp [live]
      omega
    · simp [live]

theorem clean_start (hn : 0 < n) :
    Await a b (empty n) k ↔ n * (b+1) + a + 1 ≤ k := by
  cases k with
  | zero =>
    have real : Coherent a b (empty n) := ⟨_,fits_all.mpr (by simp [empty,total_const])⟩
    simp [Await,real]
  | succ k => rw [add_one, start_iff hn, Nat.succ_le_succ_iff]

theorem last_two : Await 1 1 seven k ↔ 2 ≤ k := by
  have real : Coherent 1 1 seven := ⟨_, fits_all.mpr (by decide)⟩
  rw [exact_joint real, dite_eq_left split_seven]
  rfl

end Peaches.Joint

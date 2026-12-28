import Bench

/-! An adaptive strategy can stop when both answers no longer survive.
An inconsistent log has no live branch and earns no verdict. -/
namespace Peaches.Live
variable {n a b k : Nat} {s : Log n}

def Both (a b : Nat) (s : Log n) : Prop :=
  (∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w)

def mark (i j : Fin n) : Nat := if j = i then 1 else 0
def pass (s : Log n) (i : Fin n) : Log n :=
  ⟨fun j => s.yes j + mark i j, s.no⟩
def miss (s : Log n) (i : Fin n) : Log n :=
  ⟨s.yes, fun j => s.no j + mark i j⟩
def empty (n : Nat) : Log n := ⟨fun _ => 0, fun _ => 0⟩

/-- A deterministic decision tree with worst-case depth at most k.
Both continuations are available before the test is observed. -/
def Can (a b : Nat) (s : Log n) : Nat → Prop
  | 0 => ¬ Both a b s
  | k+1 => ¬ Both a b s ∨ ∃ i, Can a b (pass s i) k ∧ Can a b (miss s i) k

def debt (b : Nat) (s : Log n) : Nat := Total (fun j => b + 1 - s.yes j)
def remaining (a b : Nat) (s : Log n) : Nat := a - Total s.no + debt b s

theorem mark_one (i : Fin n) : Total (mark i) = 1 := total_single i (fun _ => 1)

theorem miss_count (i : Fin n) :
    Total (miss s i).no = Total s.no + 1 := by
  change Total (fun j => s.no j + mark i j) = _
  rw [total_add, mark_one]

theorem pass_cost (i : Fin n) :
    debt b (pass s i) + (if s.yes i ≤ b then 1 else 0) = debt b s := by
  unfold debt
  rw [show (if s.yes i ≤ b then 1 else 0) =
    Total (fun j => if j = i then (if s.yes j ≤ b then 1 else 0) else 0) from
      (total_single i (fun j => if s.yes j ≤ b then 1 else 0)).symm, ← total_add]
  apply congrArg Total
  funext j
  by_cases e : j = i
  · subst j
    simp only [pass, mark, ite_true]
    split <;> omega
  · simp [pass, mark, e]

theorem live_iff : Both a b s ↔ Total s.no ≤ a ∧ 0 < debt b s := by
  rw [Both, two_worlds]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i, hi⟩
    have bound := le_total (fun j => b + 1 - s.yes j) i
    unfold debt
    omega
  · intro pos
    apply Classical.byContradiction
    intro none
    have eq : (fun j => b + 1 - s.yes j) = fun _ => 0 := by
      funext j
      have big : ¬s.yes j ≤ b := fun h => none ⟨j,h⟩
      omega
    simp [debt, eq, total_const] at pos

theorem stop (done : ¬ Both a b s) (fuel : Nat) : Can a b s fuel := by
  cases fuel with
  | zero => exact done
  | succ => exact Or.inl done

theorem lower (strategy : Can a b s k) (live : Both a b s) :
    remaining a b s ≤ k := by
  induction k generalizing s with
  | zero => exact False.elim (strategy live)
  | succ k ih =>
    rw [Can] at strategy
    obtain ⟨i, yes, no⟩ := strategy.resolve_left (fun f => f live)
    obtain ⟨cap, pos⟩ := live_iff.mp live
    unfold remaining
    by_cases spare : Total s.no < a
    · have keep : Both a b (miss s i) := live_iff.mpr ⟨by rw [miss_count]; omega, pos⟩
      have bound := ih no keep
      unfold remaining at bound
      rw [miss_count] at bound
      change a - (Total s.no + 1) + debt b s ≤ k at bound
      omega
    · have cost := pass_cost (b := b) (s := s) i
      by_cases left : 0 < debt b (pass s i)
      · have bound := ih yes (live_iff.mpr ⟨cap, left⟩)
        change a - Total s.no + debt b (pass s i) ≤ k at bound
        split at cost <;> omega
      · split at cost <;> omega

theorem upper (fuel : Both a b s → remaining a b s ≤ k) :
    Can a b s k := by
  induction k generalizing s with
  | zero =>
    rw [Can]
    intro live
    have pos := (live_iff.mp live).2
    have lim := fuel live
    unfold remaining at lim
    omega
  | succ k ih =>
    by_cases live : Both a b s
    · have lim := fuel live
      obtain ⟨_, i, little⟩ := two_worlds.mp live
      rw [Can]
      refine Or.inr ⟨i, ih ?_, ih ?_⟩
      · intro _
        have cost := pass_cost (s := s) (b := b) i
        rw [ite_eq_left little] at cost
        change a - Total s.no + debt b (pass s i) ≤ k
        unfold remaining at lim
        omega
      · intro openBranch
        have still := (live_iff.mp openBranch).1
        unfold remaining at *
        rw [miss_count] at still ⊢
        change a - (Total s.no + 1) + debt b s ≤ k
        omega
    · exact stop live _

/-- The exact worst-case cost of finishing any live, partially completed audit. -/
theorem cost_iff : Can a b s k ↔ (Both a b s → remaining a b s ≤ k) :=
  ⟨lower, upper⟩

/-- Every, and only, under-covered task can begin a shortest worst-case strategy. -/
theorem optimal_first (live : Both a b s) (i : Fin n) :
    (Can a b (pass s i) (remaining a b s - 1) ∧
     Can a b (miss s i) (remaining a b s - 1)) ↔ s.yes i ≤ b := by
  have cost := pass_cost (b := b) (s := s) i
  obtain ⟨cap, pos⟩ := live_iff.mp live
  constructor
  · rintro ⟨after, _⟩
    apply Decidable.byContradiction
    intro extra
    rw [ite_eq_right extra, Nat.add_zero] at cost
    have keep : Both a b (pass s i) := live_iff.mpr ⟨cap, by omega⟩
    have lim := lower after keep
    change a - Total s.no + debt b (pass s i) ≤ remaining a b s - 1 at lim
    unfold remaining at lim
    omega
  · intro under
    rw [ite_eq_left under] at cost
    constructor
    · apply upper
      intro _
      change a - Total s.no + debt b (pass s i) ≤ remaining a b s - 1
      unfold remaining
      omega
    · apply upper
      intro after
      have bound := (live_iff.mp after).1
      unfold remaining
      rw [miss_count] at bound ⊢
      change a - (Total s.no + 1) + debt b s ≤ a - Total s.no + debt b s - 1
      omega

theorem start_iff (positive : 0 < n) :
    Can a b (empty n) k ↔ n * (b+1) + a ≤ k := by
  have live : Both a b (empty n) :=
    two_worlds.mpr ⟨by simp [empty, total_const], ⟨0, positive⟩, Nat.zero_le _⟩
  rw [cost_iff, imp_iff_right live]
  simp [remaining, empty, debt, total_const, Nat.add_comm]

/-- If there are no jobs, no work observations are needed. -/
theorem zero_jobs : Can a b (empty 0) k := by
  apply stop
  intro live
  obtain ⟨_, i, _⟩ := two_worlds.mp live
  exact Fin.elim0 i

end Peaches.Live

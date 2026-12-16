import Deal
import TwoBits

/-! Lower bounds on the first batch, with d = blanks + 1 and
s = total budget minus d. For stages after the first, two independent
unresolved pairs may have to be protected for r+1 more batches. -/
namespace Mailing

theorem last (d s : ℕ) : wins 1 full d (d+s) ↔ safe (d+s) d := by
  constructor
  · rintro (z|⟨m,len,more⟩)
    · simp [safe,z]
    have bound : guard m d := by
      intro x y ne
      by_contra! small
      have low : missed m (hide x y) < d := by rwa [omitted m x y ne]
      rcases more _ (altered x y) low with z|tie
      · omega
      exact hidden x y ne tie
    have := capacity bound
    unfold safe at *
    omega
  intro good
  refine Or.inr ⟨deal (d+s),(deal_size _).le,?_⟩
  intro k w er
  exact Or.inr (covered (deal_guard good) er w)

def admissible (r d s a : ℕ) :=
  a ≤ d+s ∧ limit a ≤ s ∧ safe a (a-s) ∧
    d + limit a ≤ a + (2*r+1)*(s-limit a)

/-- r counts batches *beyond* the first. -/
def rule : ℕ → ℕ → ℕ → Prop
  | 0,d,s => safe (d+s) d
  | r+1,d,s => ∃ a, admissible r d s a ∧ rule r (d-a) s

theorem empty_rule (r s : ℕ) : rule r 0 s := by
  induction r with
  | zero => simp [rule,safe]
  | succ r ih => exact ⟨0,by simp [admissible,safe,limit],ih⟩

/-- A prescribed first mailing with r+1 further mailings. -/
def starts (r d s : ℕ) (m : Batch) : Prop :=
  size m ≤ d+s ∧ ∀ k w, missed m k < d →
    wins (r+1) (child full k w) (d-missed m k) (d+s-size m)

def checks (r d s : ℕ) (m : Batch) : Prop :=
  size m ≤ d+s ∧ guard m (size m-s) ∧
    ∀ i, wt m i ≤ s ∧ d+wt m i ≤ size m + (2*r+1)*(s-wt m i)

theorem needed {r d s : ℕ} {m : Batch} (first : starts r d s m) :
    checks r d s m := by
  obtain ⟨len,more⟩ := first
  have cover := guard_needed len more
  rw [show size m + d - (d+s) = size m-s by omega] at cover
  refine ⟨len,cover,?_⟩
  intro i
  have wit := remaining i
  rw [←observe_yes] at wit
  have bound := retained_le len more (double_open wit)
  have sum := partition m (whole i)
  rw [heard_whole] at bound sum
  refine ⟨by omega,?_⟩
  by_cases available : missed m (whole i) < d
  · have w := more _ (next i,none) available
    rw [show d+s-size m = d-missed m (whole i) + (s-wt m i) by omega] at w
    have low := double_lower wit w
    omega
  omega

theorem first_bound {r d s : ℕ} {m : Batch} (fit : checks r d s m) :
    admissible r d s (size m) := by
  obtain ⟨i,peak⟩ := max_wt m
  obtain ⟨le,price⟩ := fit.2.2 i
  have := Nat.mul_le_mul_left (2*r+1) (Nat.sub_le_sub_left peak s)
  exact ⟨fit.1,peak.trans le,capacity fit.2.1,by omega⟩

theorem balanced {r d s a : ℕ} (fit : admissible r d s a) :
    checks r d s (deal a) := by
  unfold checks
  rw [deal_size]
  obtain ⟨len,le,cover,price⟩ := fit
  refine ⟨len,deal_guard cover,?_⟩
  intro i
  have weight := deal_weight a i
  have := Nat.mul_le_mul_left (2*r+1) (Nat.sub_le_sub_left weight s)
  exact ⟨weight.trans le,by omega⟩

theorem necessary {r d s : ℕ} (win : wins (r+1) full d (d+s)) : rule r d s := by
  induction r generalizing d with
  | zero => exact (last d s).mp win
  | succ r ih =>
    rcases win with z|⟨m,len,more⟩
    · rw [z]
      exact empty_rule ..
    refine ⟨size m,first_bound (needed ⟨len,more⟩),?_⟩
    by_cases low : size m < d
    · have prior := blank_path more
      rw [show d+s-size m = d-size m+s by omega] at prior
      exact ih prior
    rw [Nat.sub_eq_zero_of_le (by omega)]
    exact empty_rule ..

end Mailing

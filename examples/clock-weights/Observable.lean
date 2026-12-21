import Neighbors

/- Begin with a table of visible clock masses, with no assumption
   that the individual histories can be seen or independently sampled. -/
noncomputable section
namespace Observable
open Pattern Flow Moving Finset

def supported (M : Clock) :=
  ∀ n r f, r≤n → (r<f ∨ (0<r ∧ f=0)) → M n r f=0

structure Rule (M : Clock) : Prop where
  start : M 0 0 0=1
  nonneg : ∀ n r f, r≤n → 0≤M n r f
  support : supported M
  local_balance : symmetric M
  flow : conserves M

def clears (M : Clock) :=
  ∀ r, ∀ ε : ℝ, 0<ε → ∃ n, r≤n ∧ (∑ f ∈ range (r+1), M n r f)<ε

variable {M : Clock} {w : Rates}

theorem represent (g : supported M) (b : symmetric M)
    (n r f : ℕ) (l : r≤n) : M n r f = cell (rates M) n r f := by
  by_cases big : r<f
  · rw [g n r f l (.inl big),cell,absent big,Nat.cast_zero,zero_mul]
  by_cases p : 0<f
  · exact from_toggle b l (by omega) p
  have e : f=0 := by omega
  subst f
  cases r with
  | zero => exact quiet M n
  | succ r =>
    rw [g n _ _ l (.inr ⟨by omega,rfl⟩),cell,ways,Nat.cast_zero,zero_mul]

theorem recover (p : Rule M) : Law (rates M) := by
  have same := represent p.support p.local_balance
  refine ⟨p.start,?_,?_⟩
  · intro n r l
    unfold rates
    split
    · exact p.nonneg _ _ _ (by omega)
    exact p.nonneg _ _ _ l
  intro n f v
  rw [← same _ _ _ le_rfl,p.flow _ _ v]
  refine sum_congr rfl ?_
  intro i h
  have l := mem_range.mp h
  rw [same n i f (by omega),same (n+1) i f (by omega)]

theorem mask (h : Law w) : Rule (cell w) := by
  refine ⟨by simp [cell,ways,h.start],?_,?_,toggle w,h.balance⟩
  · intro n r f l
    exact mul_nonneg (Nat.cast_nonneg _) (h.nonneg n r l)
  intro n r f _ g
  rcases g with v|⟨v,e⟩
  · simp [cell,absent v]
  subst f
  cases r with
  | zero => omega
  | succ r => simp [cell,ways]

theorem active (p : Rule M) : clears M ↔ live (rates M) := by
  have e : ∀ n r, r≤n →
      ∑ f ∈ range (r+1), M n r f=Settlement.observe (rates M) n r := by
    intro n r l
    rw [Settlement.observe,← row_mass]
    exact sum_congr rfl (fun f _ => represent p.support p.local_balance n r f l)
  constructor
  · intro h r
    apply whole_row.mpr
    intro ε z
    obtain ⟨n,l,g⟩ := h r ε z
    exact ⟨n,l,by rwa [← e _ _ l]⟩
  intro g r ε z
  obtain ⟨n,l,h⟩ := (whole_row.mp (g r)) ε z
  exact ⟨n,l,by rwa [e _ _ l]⟩

theorem answer (p : Rule M) (h : clears M) (n r f : ℕ) (l : r≤n) :
    M n r f = (ways r f:ℝ)/2^n := by
  rw [represent p.support p.local_balance n r f l]
  exact Moving.unique (recover p) ((active p).mp h) n r f l

theorem exists_solution :
    Rule (cell (fun n _ => fair n)) ∧ clears (cell (fun n _ => fair n)) := by
  refine ⟨mask fair_law,?_⟩
  intro r ε p
  obtain ⟨n,l,h⟩ := small r (div_pos p (size_pos r))
  refine ⟨n,l,?_⟩
  rw [row_mass,mul_comm]
  exact (lt_div_iff₀ (size_pos r)).mp h

/-- Every unfiltered Boolean test of the clock has a dyadic mass. -/
theorem grid (p : Rule M) (h : clears M) (n : ℕ) (pick : ℕ → ℕ → Bool) :
    ∃ m : ℕ, (∑ r ∈ range (n+1), ∑ f ∈ range (r+1),
      if pick r f then M n r f else 0) = (m:ℝ)/2^n := by
  refine ⟨∑ r ∈ range (n+1), ∑ f ∈ range (r+1),
    if pick r f then ways r f else 0,?_⟩
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro r m
  rw [Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro f _
  by_cases e : pick r f = true
  · simp only [ite_eq_left e,← div_eq_mul_inv]
    exact answer p h _ _ _ (Nat.le_of_lt_succ (mem_range.mp m))
  simp [e]

end Observable

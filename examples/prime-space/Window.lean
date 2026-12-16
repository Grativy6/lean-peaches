import FirstColumn

/-! A prime in the top half of a row divides a single interval of entries.
Its ability to replace another prime depends on just the first hit. -/
namespace PrimeWorkshop.Frontier

variable {p n q i : ℕ}

theorem left_window (pr : q.Prime) (le : q ≤ n) (top : n < q+q) (lt : i < q) :
    q ∣ n.choose i ↔ n-q < i := by
  have en : n % q = n-q := by rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega)]
  apply not_iff_not.mp
  rw [lucas_step pr,Nat.div_eq_of_lt lt,Nat.choose_zero_right,en,Nat.mod_eq_of_lt lt]
  simp [pr.not_dvd_one]

theorem window (pr : q.Prime) (le : q ≤ n) (top : n < q+q) (bound : i ≤ n) :
    q ∣ n.choose i ↔ n-q < i ∧ i < q := by
  by_cases lo : i < q
  · rw [left_window pr le top lo,and_iff_left lo]
  have lt : n-i < q := by omega
  rw [← Nat.choose_symm bound,left_window pr le top lt]
  omega

theorem first_test (pp : p.Prime) (pq : q.Prime) (le : q ≤ n) (top : n < q+q) :
    wider n p q ↔ n-q < first p n := by
  constructor
  · intro h
    by_contra! lo
    have pos := first_pos pp n
    have := pq.pos
    have hit := h.2 _ ⟨pos,by omega⟩ (first_char pp n).1
    exact lo.not_gt ((window pq le top (by omega)).mp hit).1
  intro small
  refine ⟨pq,?_⟩
  rintro i ⟨_,hi⟩ hit
  have a := (first_char pp n).2 i hit
  have b := (first_char pp n).2 (n-i) (by rwa [Nat.choose_symm hi.le])
  exact (window pq le top hi.le).mpr ⟨by omega,by omega⟩

theorem quick (pp : p.Prime) (pq : q.Prime) (le : q ≤ n) (top : n < q+q)
    (short : n-q ≤ n%p) : wider n p q :=
  (first_test pp pq le top).mpr (Nat.lt_of_lt_of_le (by omega) (first_floor pp n))

/-- The top prime plus prime divisors of the short interval above it suffice. -/
def candidates (n q : ℕ) : Roster :=
  insert q ((Finset.range (n+1)).filter fun p => p.Prime ∧
    ∃ j ∈ Finset.Ioc q n, p ∣ j)

theorem pool_window (pq : q.Prime) (le : q ≤ n) (top : n < q+q) :
    reduction n (candidates n q) := by
  intro p pp
  by_cases h : n-q ≤ n%p
  · exact ⟨q,Finset.mem_insert_self ..,quick pp pq le top h⟩
  have a : q < n-n%p := by omega
  have b : p ∣ n-n%p := by
    have e : n-n%p = p*(n/p) := by have := Nat.mod_add_div n p;omega
    rw [e]
    exact dvd_mul_right ..
  have low := Nat.le_of_dvd (by omega : 0 < n-n%p) b
  exact ⟨p,Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),pp,n-n%p,Finset.mem_Ioc.mpr ⟨a,by omega⟩,b⟩),
    pp,fun _ _ d => d⟩

end PrimeWorkshop.Frontier

import Support

/-! Store all the positions where a prime fails to divide the coefficient
in one nonnegative integer. A bit at i represents column i, including the
two endpoints. A scale argument permits inserting zeros between positions. -/
namespace PrimeWorkshop.Frontier

/-- n copies of x, shifted by multiples of w. At each level compute
only the half-length pattern. The bit sets need not be disjoint. -/
def copies (x w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n =>
    if n = 0 then 0 else
    let j := n/2
    let y := copies x w f j
    (y ||| (y <<< (w*j))) ||| (if n%2 = 0 then 0 else x <<< (w*(j+j)))

theorem move (x s i : ℕ) :
    (x <<< s).testBit i = true ↔ ∃ j, x.testBit j = true ∧ i = s + j := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨i-s,e,by omega⟩
  rintro ⟨j,e,rfl⟩
  exact ⟨by omega,by simpa⟩

theorem copies_iff (x w f n i : ℕ) (small : n < 2^f) :
    (copies x w f n).testBit i = true ↔
    ∃ j < n, ∃ b, x.testBit b = true ∧ i = w*j+b := by
  induction f generalizing n i with
  | zero =>
    have e : n=0 := by simpa using small
    simp [e,copies]
  | succ f ih =>
    by_cases hz : n=0
    · simp [hz,copies]
    rw [pow_succ] at small
    have half : n/2 < 2^f := by omega
    rw [copies,ite_eq_right hz]
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rw [ih _ _ half,move]
    have final :
        (if n%2 = 0 then 0 else x <<< (w*(n/2+n/2))).testBit i = true ↔
        n%2 ≠ 0 ∧ ∃ b, x.testBit b = true ∧ i = w*(n/2+n/2)+b := by
      by_cases h : n%2 = 0
      · simp [h]
      rw [ite_eq_right h,move,and_iff_right h]
    rw [final]
    constructor
    · rintro ((⟨j,hj,b,e,eq⟩|⟨c,ec,eq⟩)|⟨odd,b,e,eq⟩)
      · exact ⟨j,by omega,b,e,eq⟩
      · obtain ⟨j,hj,b,eb,rfl⟩ := (ih _ _ half).mp ec
        exact ⟨n/2+j,by omega,b,eb,by rw [mul_add,add_assoc];exact eq⟩
      exact ⟨n/2+n/2,by omega,b,e,eq⟩
    rintro ⟨j,hj,b,hb,eq⟩
    by_cases l : j<n/2
    · exact Or.inl (Or.inl ⟨j,l,b,hb,eq⟩)
    by_cases h : j<n/2+n/2
    · refine Or.inl (Or.inr ⟨w*(j-n/2)+b,(ih _ _ half).mpr
        ⟨j-n/2,by omega,b,hb,rfl⟩,?_⟩)
      rw [←add_assoc,←mul_add,Nat.add_sub_of_le (by omega : n/2 ≤ j)]
      exact eq
    right
    have e : j=n/2+n/2 := by omega
    exact ⟨by omega,b,hb,by rw [←e];exact eq⟩

/-- Base-p column test, with the remainder digit stored at the lowest scale. -/
def strip (p width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f+1, n, w =>
    if n < p then copies 1 w width (n+1)
    else copies (strip p width f (n/p) (w*p)) w width (n%p+1)

theorem lucas_step {n k p : ℕ} (prime : p.Prime) :
    ¬ p ∣ n.choose k ↔ k%p ≤ n%p ∧ ¬p ∣ (n/p).choose (k/p) := by
  have : Fact p.Prime := ⟨prime⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=k)
  have small : p ∣ (n%p).choose (k%p) ↔ n%p < k%p := by
    constructor
    · intro dvd
      by_contra! le
      have high := prime.dvd_factorial.mp
        (show p ∣ (n%p).factorial by
          rw [←Nat.choose_mul_factorial_mul_factorial le]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _)
      exact (Nat.mod_lt n prime.pos).not_ge high
    intro lt
    simp [Nat.choose_eq_zero_of_lt lt]
  rw [h.dvd_iff (dvd_refl _),prime.dvd_mul,small,not_or,not_lt]

end PrimeWorkshop.Frontier

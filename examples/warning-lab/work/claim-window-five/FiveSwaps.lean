import Warnings

/- Five swaps. All of the arithmetic below uses Lean's bundled libraries.
   We keep the original K.ways, K.size and Warning.Extra throughout. -/
namespace Window.Warning
open Window.K

-- Mark one element of a (j+1)-subset of n+1 positions in two ways.
theorem adjacent (n j : Nat) :
    (j+1) * (choose n j + choose n (j+1)) = (n+1) * choose n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [choose]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [choose] at h ⊢
      omega
    | succ j =>
      have a := ih j
      have b := ih (j+1)
      rw [choose, choose]
      grind

-- Pair the six terms 0/1, 2/3 and 4/5. The common denominator is 15.
def cofactor (n : Nat) : Nat := 15 + 5 * choose n 2 + 3 * choose n 4

theorem five_factor (n : Nat) : 15 * ways n 5 = (n+1) * cofactor n := by
  have a := adjacent n 0
  have b := adjacent n 2
  have c := adjacent n 4
  simp only [choose] at a
  rw [increment n 4, increment n 3, increment n 2, increment n 1,
      increment n 0, zero_limit]
  unfold cofactor
  grind

-- If n+1 is a multiple of 8, the adjacent sums through j=3 are even.
-- Start from choose n 0 = 1 and walk to the right.
theorem cofactor_odd (n : Nat) (h : 8 ∣ n+1) : cofactor n % 2 = 1 := by
  have pairs (j : Nat) : 8 ∣ (j+1) * (choose n j + choose n (j+1)) := by
    rw [adjacent]
    exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
  have a := pairs 0
  have b := pairs 1
  have c := pairs 2
  have d := pairs 3
  have start : choose n 0 = 1 := by rw [choose]
  simp only [Nat.reduceAdd] at a b c d
  have c1 : choose n 1 % 2 = 1 := by omega
  have c2 : choose n 2 % 2 = 1 := by omega
  have c3 : choose n 3 % 2 = 1 := by omega
  have c4 : choose n 4 % 2 = 1 := by omega
  unfold cofactor
  omega

-- Avoid evaluating the recursive Pascal triangle in the final small check.
theorem cofactor_formula (s : Nat) :
    8 * cofactor (s+3) = 120 + (s+3)*(s+2)*(20 + (s+1)*s) := by
  have a := adjacent (s+3) 0
  have b := adjacent (s+3) 1
  have c := adjacent (s+3) 2
  have d := adjacent (s+3) 3
  rw [show choose (s+3) 0 = 1 from rfl] at a
  unfold cofactor
  grind

-- An arbitrary number of twos on the right can be trimmed to the budget d.
theorem trim_twos {x m b d : Nat} (h : x ∣ m * 2^b) (cap : ¬ 2^(d+1) ∣ x) :
    x ∣ m * 2^d := by
  induction d generalizing x with
  | zero =>
    have odd : x % 2 = 1 := by change ¬2 ∣ x at cap; omega
    have co : x.Coprime 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 2 x, odd]
      decide
    simpa only [Nat.pow_zero, Nat.mul_one] using (co.pow_right b).dvd_of_dvd_mul_right h
  | succ d ih =>
    by_cases cut : ¬2^(d+1) ∣ x
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.dvd_trans (ih h cut) (Nat.dvd_mul_right _ _)
    have even : 2 ∣ x := Nat.dvd_trans (Nat.dvd_mul_left _ (2^d))
      (by rw [← Nat.pow_succ]; exact Decidable.byContradiction cut)
    obtain ⟨z,rfl⟩ : ∃ z, x = z * 2 := ⟨x/2,by omega⟩
    have low : ¬2^(d+1) ∣ z := by
      intro hz
      apply cap
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul_right hz 2
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have div : z ∣ m * 2^b := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
    exact Nat.mul_dvd_mul_right (ih div low) 2

theorem five_divisor (n : Nat) (h : Extra n 5) : n+1 ∣ 60 := by
  have lo : 11 ≤ n := lower_half _ _ h
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
  have eq := five_factor n
  rw [p] at eq
  have small : ¬8 ∣ n+1 := by
    intro e
    have odd := cofactor_odd n e
    have div : cofactor n ∣ 15 * 2^b := ⟨n+1,eq.trans (Nat.mul_comm _ _)⟩
    have cap : ¬2^(0+1) ∣ cofactor n := by change ¬2 ∣ cofactor n; omega
    have le := Nat.le_of_dvd (by decide : 0 < 15 * 2^0) (trim_twos div cap)
    obtain ⟨s,rfl⟩ : ∃ s, n = s+3 := ⟨n-3,by omega⟩
    have := cofactor_formula s
    have pos : 0 < (s+3)*(s+2)*(20+(s+1)*s) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  exact trim_twos (m := 15) (b := b) (d := 2) ⟨cofactor n,eq⟩ small

def FiveCandidate (n : Nat) : Prop := 11 ≤ n ∧ n+1 ∣ 60

theorem five_candidates (n : Nat) : FiveCandidate n ↔
    n = 11 ∨ n = 14 ∨ n = 19 ∨ n = 29 ∨ n = 59 := by
  have tab : ∀ v : Fin 60, 11 ≤ v.val → v.val+1 ∣ 60 →
      v.val = 11 ∨ v.val = 14 ∨ v.val = 19 ∨ v.val = 29 ∨ v.val = 59 := by decide +kernel
  constructor
  · rintro ⟨lo,div⟩
    exact tab ⟨n,Nat.le_of_dvd (by decide) div⟩ lo div
  · rintro (rfl|rfl|rfl|rfl|rfl) <;> unfold FiveCandidate <;> decide

theorem five_count (n : Nat) (lo : 3 ≤ n) :
    ways n 5 = (n+1) * (120 + n*(n-1)*(20+(n-2)*(n-3))) / 120 := by
  have d := cofactor_formula (n-3)
  rw [show n-3+3=n by omega, show n-3+2=n-1 by omega, show n-3+1=n-2 by omega] at d
  rw [← d, ← Nat.mul_assoc, Nat.mul_right_comm, ← five_factor]
  rw [show 15 * ways n 5 * 8 = 120 * ways n 5 by grind, Nat.mul_div_cancel_left _ (by decide)]

theorem five_table : ways 11 5 = 1024 ∧ ways 14 5 = 3473 ∧ ways 19 5 = 16664 ∧
    ways 29 5 = 146596 ∧ ways 59 5 = 5495792 := by
  rw [five_count 11 (by decide),five_count 14 (by decide),five_count 19 (by decide),
      five_count 29 (by decide),five_count 59 (by decide)]
  decide +kernel

-- The five low bits suffice after the divisor test. All powers in this
-- range are divisible by 32. No search over larger exponents is needed.
theorem low_five (n : Nat) (h : FiveCandidate n) : ways n 5 % 32 = 0 ↔ n = 11 := by
  obtain ⟨a,b,c,d,e⟩ := five_table
  rcases (five_candidates n).mp h with rfl|rfl|rfl|rfl|rfl <;> simp only [a,b,c,d,e] <;> decide

theorem five_iff (n : Nat) : Extra n 5 ↔ n = 11 := by
  constructor
  · intro h
    have cand : FiveCandidate n := ⟨lower_half _ _ h,five_divisor _ h⟩
    have big : 2^5 ≤ ways n 5 := by
      obtain ⟨a,b,c,d,e⟩ := five_table
      rcases (five_candidates n).mp cand with rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
    apply (low_five n cand).mp
    rw [p, ← Nat.dvd_iff_mod_eq_zero]
    rw [p] at big
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp big)
  · rintro rfl
    exact halfway 5

-- The binomial sum can fill a width even when a violation is impossible.
theorem five_power_cases (n : Nat) :
    (∃ b : Nat, ((List.range 6).map (choose n)).sum = 2^b) ↔ n ≤ 5 ∨ n = 11 := by
  rw [← binomial_sum n 5]
  by_cases h : 5 < n
  · rw [← five_iff, power_iff, and_iff_right h, or_iff_right (Nat.not_le.mpr h)]
  · have lo := Nat.le_of_not_gt h
    exact iff_of_true ⟨n,saturated _ _ lo⟩ (Or.inl lo)

-- Even arbitrary fixed-width senders and receivers cannot do better.
theorem eleven_prices :
    size 11 5 false = 1024 ∧ size 11 5 true = 1025 ∧
    (∀ b, Adequate 11 5 false b ↔ 10 ≤ b) ∧
    (∀ b, Adequate 11 5 true b ↔ 11 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := odd_half 5
  change ways 11 5 = 1024 at count
  refine ⟨by simp [size,count],by simp [size,count],?_,?_⟩
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

-- A sixth actual swap produces the first warning, encoded as 1024.
theorem sixth_swap (xs : List Bool) (len : xs.length = 11) (h : 5 < weight xs) :
    wire 5 xs = 1024 ∧ receive 11 5 (wire 5 xs) = .overflow := by
  rw [wire, (overflow_iff 5 xs).mpr h, len, code]
  have count := five_table.1
  rw [count]
  simp [receive,size,readCode,count]

#print axioms adjacent
#print axioms five_factor
#print axioms cofactor_odd
#print axioms cofactor_formula
#print axioms trim_twos
#print axioms five_divisor
#print axioms five_candidates
#print axioms five_count
#print axioms five_table
#print axioms low_five
#print axioms five_iff
#print axioms five_power_cases
#print axioms eleven_prices
#print axioms sixth_swap
end Window.Warning

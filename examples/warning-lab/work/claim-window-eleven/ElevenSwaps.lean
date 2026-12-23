import NineSwaps

/- Apply the general odd-limit bound to eleven changes. Here x is n+1,
   so the divisor test never enumerates the infinite range of n. -/
namespace Window.Warning
open Window.K

def elevenCount (n : Nat) := (along n 11).2

theorem eleven_count (n : Nat) : ways n 11 = elevenCount n := by
  rw [elevenCount, along_exact]

theorem eleven_limit :
    Odd.denom 5 = 10395 ∧ Odd.total 5 = 19524 ∧ Odd.limit 5 = 332640 := by
  decide +kernel

theorem eleven_test (n : Nat) :
    Extra n 11 ↔ 23 ≤ n ∧ n+1 ∣ 332640 ∧
      elevenCount n = 2^(elevenCount n).log2 := by
  have h := Odd.finite_test 5 n (by decide)
  rw [eleven_limit.2.2] at h
  change Extra n 11 ↔ 23 ≤ n ∧ n < 332640 ∧ n+1 ∣ 332640 ∧ _ at h
  rw [h, eleven_count]
  constructor
  · rintro ⟨lo,_,d,p⟩
    exact ⟨lo,d,p⟩
  · rintro ⟨lo,d,p⟩
    exact ⟨lo,Nat.le_of_dvd (by decide) d,d,p⟩

private def checked (x : Nat) : Prop :=
  24 ≤ x → elevenCount (x-1) = 2^(elevenCount (x-1)).log2 → x = 24

private instance (x : Nat) : Decidable (checked x) := by unfold checked; infer_instance

-- For every positive divisor at most 576, check it and its partner.
-- The tabulation is over exact natural numbers in the kernel.
set_option maxHeartbeats 6000000 in
private theorem small_side : ∀ d : Fin 577, 0 < d.val → d.val ∣ 332640 →
    checked d.val ∧ checked (332640 / d.val) := by decide +kernel

private theorem all_divisors (x : Nat) (dv : x ∣ 332640) : checked x := by
  obtain ⟨y,e⟩ := dv
  have xp : 0 < x := by
    by_cases h : x = 0
    · rw [h,Nat.zero_mul] at e; contradiction
    · omega
  have yp : 0 < y := by
    by_cases h : y = 0
    · rw [h,Nat.mul_zero] at e; contradiction
    · omega
  by_cases lo : x < 577
  · exact (small_side ⟨x,lo⟩ xp ⟨y,e⟩).1
  have ylo : y < 577 := by
    by_cases high : 577 ≤ y
    · have ge : 577*577 ≤ x*y := Nat.mul_le_mul (by omega) high
      omega
    · omega
  have dy : y ∣ 332640 := ⟨x,e.trans (Nat.mul_comm _ _)⟩
  have q : 332640/y = x := by rw [e,Nat.mul_div_cancel _ yp]
  rw [← q]
  exact (small_side ⟨y,ylo⟩ yp dy).2

theorem eleven_iff (n : Nat) : Extra n 11 ↔ n = 23 := by
  constructor
  · intro h
    obtain ⟨lo,d,p⟩ := (eleven_test n).mp h
    have test := all_divisors (n+1) d
    unfold checked at test
    rw [Nat.add_sub_cancel] at test
    have := test (by omega) p
    omega
  · rintro rfl
    exact halfway 11

theorem eleven_power_cases (n : Nat) :
    (∃ b : Nat, ((List.range 12).map (choose n)).sum = 2^b) ↔ n ≤ 11 ∨ n = 23 := by
  rw [← binomial_sum n 11]
  by_cases h : 11 < n
  · rw [← eleven_iff, power_iff, and_iff_right h, or_iff_right (Nat.not_le.mpr h)]
  · have lo := Nat.le_of_not_gt h
    exact iff_of_true ⟨n,saturated _ _ lo⟩ (Or.inl lo)

theorem twenty_three_prices :
    size 23 11 false = 4194304 ∧ size 23 11 true = 4194305 ∧
    (∀ b, Adequate 23 11 false b ↔ 22 ≤ b) ∧
    (∀ b, Adequate 23 11 true b ↔ 23 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := odd_half 11
  change ways 23 11 = 4194304 at count
  refine ⟨by simp [size,count],by simp [size,count],?_,?_⟩
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem twelfth_swap (xs : List Bool) (len : xs.length = 23) (h : 11 < weight xs) :
    wire 11 xs = 4194304 ∧ receive 23 11 (wire 11 xs) = .overflow := by
  rw [wire,(overflow_iff 11 xs).mpr h,len,code]
  have count : ways 23 11 = 4194304 := (odd_half 11).1
  rw [count]
  simp [receive,size,readCode,count]

-- Read the same table sideways. There are exactly two positive
-- allowances that cost a bit at n = 23. Zero is a third case.
theorem at_twenty_three (k : Nat) : Extra 23 k ↔ k = 0 ∨ k = 3 ∨ k = 11 := by
  constructor
  · intro h
    have le := lower_half _ _ h
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
    have tab : ∀ i : Fin 12, (along 23 i.val).2 = 2^((along 23 i.val).2).log2 →
        i.val = 0 ∨ i.val = 3 ∨ i.val = 11 := by decide +kernel
    apply tab ⟨k,by omega⟩
    change (along 23 k).2 = 2^((along 23 k).2).log2
    simp only [along_exact,p,Nat.log2_two_pow]
  · rintro (rfl|rfl|rfl)
    · exact (zero_iff _).mpr (by decide)
    · exact (three_iff _).mpr (Or.inr rfl)
    · exact halfway 11

theorem square_at_twenty_three :
    ways 23 3 = 2048 ∧ ways 23 11 = (ways 23 3)^2 := by
  have h : ways 23 3 = 2048 := by have := cubic 23; omega
  rw [h, show ways 23 11 = 4194304 from (odd_half 11).1]
  decide

#print axioms eleven_count
#print axioms eleven_limit
#print axioms eleven_test
#print axioms eleven_iff
#print axioms eleven_power_cases
#print axioms twenty_three_prices
#print axioms twelfth_swap
#print axioms at_twenty_three
#print axioms square_at_twenty_three
end Window.Warning

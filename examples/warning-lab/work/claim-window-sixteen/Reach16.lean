import Table16

/- This is an unbounded implication for every *possible* second hit,
   and a bounded uniqueness theorem. No residual threshold is assumed
   impossible here. -/
namespace Window.Warning
open Window.K Lift
set_option exponentiation.threshold 20000
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem sixteen_next (n : Nat) (hit : Extra n 16) (other : n ≠ 33) :
    2881672198 ≤ n ∧ 2^436 ≤ n ∧ 2^6800 ≤ n ∧ 2^8192 ≤ n ∧
    n % 2^8209 = seed8205 (branch 4 n) := by
  have d1 : 2^33 ∣ ways n 16 := later_hit 4 n hit other
  have h1 := advance 4 33 2881672198 n seed33 valid33 d1
  have d2 := grow 4 n 2881672198 440 hit h1 (by decide +kernel)
  have h2 := advance 4 440 (2^436) n seed440 valid440 d2
  have d3 := grow 4 n (2^436) 6800 hit h2 (by decide +kernel)
  have h3 := advance 4 6800 (2^6800) n seed6800 valid6800 d3
  have d4 := grow 4 n (2^6800) 8205 hit h3 (by decide +kernel)
  have h4 := advance 4 8205 (2^8192) n seed8205 valid8205 d4
  exact ⟨h1,h2,h3,h4,(certificate_iff _ _ _ _ valid8205 n).mp d4⟩

theorem sixteen_below (n : Nat) (cap : n < 2^8192) : Extra n 16 ↔ n = 33 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro other
    exact (Nat.not_le.mpr cap) (sixteen_next n h other).2.2.2.1
  · rintro rfl
    exact halfway 16

theorem sixteen_powers_below (n : Nat) (cap : n < 2^8192) :
    (∃ b : Nat, ((List.range 17).map (choose n)).sum = 2^b) ↔ n ≤ 16 ∨ n = 33 := by
  rw [←binomial_sum n 16]
  by_cases h : 16 < n
  · rw [←sixteen_below n cap, power_iff, and_iff_right h, or_iff_right (Nat.not_le.mpr h)]
  · have lo := Nat.le_of_not_gt h
    exact iff_of_true ⟨n,saturated _ _ lo⟩ (Or.inl lo)

-- This is the first number of runs with 33 zeroes at the right end
-- of its count. The count itself is *not* a power of two.
theorem first_33_zeroes :
    (∀ n, 2^33 ∣ ways n 16 → 2881672198 ≤ n) ∧
    2^33 ∣ ways 2881672198 16 ∧ ¬ Extra 2881672198 16 := by
  refine ⟨fun n d => advance 4 33 2881672198 n seed33 valid33 d, ?_, ?_⟩
  · exact (certificate_iff _ _ _ _ valid33 2881672198).mpr (by decide +kernel)
  · rw [sixteen_below _ (by decide +kernel)]
    decide

theorem thirty_three_prices :
    size 33 16 false = 4294967296 ∧ size 33 16 true = 4294967297 ∧
    (∀ b, Adequate 33 16 false b ↔ 32 ≤ b) ∧
    (∀ b, Adequate 33 16 true b ↔ 33 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := odd_half 16
  change ways 33 16 = 4294967296 at count
  refine ⟨by simp [size,count],by simp [size,count],?_,?_⟩
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem seventeenth_swap (xs : List Bool) (len : xs.length = 33) (h : 16 < weight xs) :
    wire 16 xs = 4294967296 ∧ receive 33 16 (wire 16 xs) = .overflow := by
  rw [wire,(overflow_iff 16 xs).mpr h,len,code]
  have count : ways 33 16 = 4294967296 := (odd_half 16).1
  rw [count]
  simp [receive,size,readCode,count]

theorem at_thirty_three (k : Nat) : Extra 33 k ↔ k = 0 ∨ k = 16 := by
  constructor
  · intro h
    have le := lower_half _ _ h
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
    have tab : ∀ i : Fin 17, (along 33 i.val).2 = 2^((along 33 i.val).2).log2 →
        i.val = 0 ∨ i.val = 16 := by decide +kernel
    apply tab ⟨k,by omega⟩
    change (along 33 k).2 = 2^((along 33 k).2).log2
    simp only [along_exact,p,Nat.log2_two_pow]
  · rintro (rfl|rfl)
    · exact (zero_iff _).mpr (by decide)
    · exact halfway 16

end Window.Warning

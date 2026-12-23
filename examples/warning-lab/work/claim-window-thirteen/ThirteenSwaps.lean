import OddRows

namespace Window.Warning
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
open Window.K

-- 13 = 2·6 + 1. Replace 3·5·7·9·11·13 by lcm(1,3,...,13).
def thirteenFactors : List Nat := Odd.parts 6
def thirteenRows := Odd.rows 6 thirteenFactors
def thirteenCount (n : Nat) := (along n 13).2

theorem thirteen_limit :
    Odd.denom 6 = 135135 ∧ Odd.total 6 = 264207 ∧ Odd.limit 6 = 1081080 ∧
    Odd.common 6 = 45045 ∧ Odd.depth 6 = 3 ∧ Odd.bound 6 = 360360 ∧
    thirteenFactors = [8,9,5,7,11,13] ∧ thirteenFactors.prod = Odd.bound 6 := by decide +kernel

theorem thirteen_rows (n : Nat) : n ∈ thirteenRows ↔ 27 ≤ n ∧ n+1 ∣ 360360 := by
  have h := Odd.rows_iff 6 n thirteenFactors (by decide)
  exact h

theorem thirteen_inventory : thirteenRows.length = 171 ∧ thirteenRows.Nodup := by
  decide +kernel

theorem thirteen_count (n : Nat) : ways n 13 = thirteenCount n := by
  rw [thirteenCount,along_exact]

-- A second way to check the conclusion will use only the low bits.
theorem thirteen_iff (n : Nat) : Extra n 13 ↔ n = 27 := by
  have h := Odd.winners_iff 6 n (by decide)
  have test : Odd.winners 6 = [27] := by decide +kernel
  rw [test,List.mem_singleton] at h
  exact h.symm

theorem thirteen_power_cases (n : Nat) :
    (∃ b : Nat, ((List.range 14).map (choose n)).sum = 2^b) ↔ n ≤ 13 ∨ n = 27 := by
  rw [← binomial_sum n 13]
  by_cases h : 13 < n
  · rw [← thirteen_iff, power_iff, and_iff_right h, or_iff_right (Nat.not_le.mpr h)]
  · have lo := Nat.le_of_not_gt h
    exact iff_of_true ⟨n,saturated _ _ lo⟩ (Or.inl lo)

theorem twenty_seven_prices :
    size 27 13 false = 67108864 ∧ size 27 13 true = 67108865 ∧
    (∀ b, Adequate 27 13 false b ↔ 26 ≤ b) ∧
    (∀ b, Adequate 27 13 true b ↔ 27 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := odd_half 13
  change ways 27 13 = 67108864 at count
  refine ⟨by simp [size,count],by simp [size,count],?_,?_⟩
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem fourteenth_swap (xs : List Bool) (len : xs.length = 27) (h : 13 < weight xs) :
    wire 13 xs = 67108864 ∧ receive 27 13 (wire 13 xs) = .overflow := by
  rw [wire,(overflow_iff 13 xs).mpr h,len,code]
  have count : ways 27 13 = 67108864 := (odd_half 13).1
  rw [count]
  simp [receive,size,readCode,count]

-- Turn the table around at twenty-seven runs.
theorem at_twenty_seven (k : Nat) : Extra 27 k ↔ k = 0 ∨ k = 13 := by
  constructor
  · intro h
    have le := lower_half _ _ h
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
    have tab : ∀ i : Fin 14, (along 27 i.val).2 = 2^((along 27 i.val).2).log2 →
        i.val = 0 ∨ i.val = 13 := by decide +kernel
    apply tab ⟨k,by omega⟩
    change (along 27 k).2 = 2^((along 27 k).2).log2
    simp only [along_exact,p,Nat.log2_two_pow]
  · rintro (rfl|rfl)
    · exact (zero_iff _).mpr (by decide)
    · exact halfway 13

def visible (bits : Nat) :=
  thirteenRows.filter (fun n => decide (thirteenCount n % 2^bits = 0))

theorem last_two :
    visible 11 = [27,5147] ∧ visible 12 = [27] ∧
    thirteenCount 5147 % 4096 = 2048 := by decide +kernel

theorem last_split (n : Nat) :
    (Odd.candidate 6 n ∧ 2^12 ∣ ways n 13) ↔ n = 27 := by
  have t : (n ∈ visible 12) ↔ n = 27 := by rw [last_two.2.1,List.mem_singleton]
  unfold visible thirteenRows at t
  rw [List.mem_filter,Odd.rows_iff 6 n thirteenFactors (by decide),decide_eq_true_eq] at t
  rw [thirteen_count,Nat.dvd_iff_mod_eq_zero]
  exact t

-- Paid warnings would need at least 26 trailing zeroes. Just 12
-- already single out the winner among the candidate rows.
theorem thirteen_from_twelve (n : Nat) : Extra n 13 ↔ n = 27 := by
  constructor
  · intro h
    have d := Odd.compact_divisor 6 n (by decide) h
    exact (last_split n).mp ⟨⟨lower_half _ _ h,d⟩,
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by decide : 12 ≤ 2*13)) (halfway_divides n 13 h)⟩
  · rintro rfl
    exact halfway 13

def Identifies (bits : Nat) : Prop :=
  ∀ n, Odd.candidate 6 n → ways n 13 % 2^bits = 2^26 % 2^bits → n = 27

theorem twelve_bits_iff (bits : Nat) : Identifies bits ↔ 12 ≤ bits := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro bad
    have at11 : ways 5147 13 % 2^11 = 2^26 % 2^11 := by
      rw [thirteen_count]
      decide +kernel
    have dv := Nat.pow_dvd_pow 2 (show bits ≤ 11 by omega)
    have atB := congrArg (· % 2^bits) at11
    rw [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv] at atB
    have e := h 5147 (by decide +kernel) atB
    exact (by decide : 5147 ≠ 27) e
  · intro lo n hn eq
    have dv := Nat.pow_dvd_pow 2 lo
    have t := congrArg (· % 2^12) eq
    rw [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv] at t
    have z : 2^26 % 2^12 = 0 := by decide
    exact (last_split n).mp ⟨hn,Nat.dvd_of_mod_eq_zero (t.trans z)⟩

end Window.Warning

#print axioms Window.Warning.thirteen_limit
#print axioms Window.Warning.thirteen_rows
#print axioms Window.Warning.thirteen_inventory
#print axioms Window.Warning.thirteen_count
#print axioms Window.Warning.thirteen_iff
#print axioms Window.Warning.thirteen_power_cases
#print axioms Window.Warning.twenty_seven_prices
#print axioms Window.Warning.fourteenth_swap
#print axioms Window.Warning.at_twenty_seven
#print axioms Window.Warning.last_two
#print axioms Window.Warning.last_split
#print axioms Window.Warning.thirteen_from_twelve
#print axioms Window.Warning.twelve_bits_iff

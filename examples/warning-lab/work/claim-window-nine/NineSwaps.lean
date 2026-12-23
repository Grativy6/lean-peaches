import OddLimit

/- Apply the earlier odd-limit stopping rule to nine permitted swaps.
   Compute a single binomial row from left to right. The formal target
   remains the minimum width defined for arbitrary senders and readers. -/
namespace Window.Warning
open Window.K

-- Pair the newest coefficient with the cumulative count through it.
def along (n : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | k+1 =>
    let p := along n k
    let next := (n+1)*p.1 / (k+1) - p.1
    (next, p.2 + next)

theorem along_exact (n k : Nat) : along n k = (choose n k,ways n k) := by
  induction k with
  | zero => simp [along,choose,zero_limit]
  | succ k ih =>
    have step : (n+1)*choose n k/(k+1) = choose n k + choose n (k+1) := by
      rw [← adjacent, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    rw [along, ih, increment]
    simp only [step,Nat.add_sub_cancel_left]

def nineCount (n : Nat) := (along n 9).2

theorem nine_count (n : Nat) : ways n 9 = nineCount n := by
  rw [nineCount,along_exact]

def NineCandidate (n : Nat) : Prop := 19 ≤ n ∧ n+1 ∣ 7560
instance (n : Nat) : Decidable (NineCandidate n) := by unfold NineCandidate; infer_instance

theorem nine_test (n : Nat) :
    Extra n 9 ↔ NineCandidate n ∧ nineCount n = 2^(nineCount n).log2 := by
  have cost := Odd.finite_test 4 n (by decide)
  have bound : Odd.limit 4 = 7560 := Odd.first_limits.2.2.2
  rw [bound] at cost
  change Extra n 9 ↔ 19 ≤ n ∧ n < 7560 ∧ n+1 ∣ 7560 ∧ _ at cost
  rw [cost,nine_count]
  constructor
  · rintro ⟨lo,_,div,e⟩
    exact ⟨⟨lo,div⟩,e⟩
  · rintro ⟨⟨lo,div⟩,e⟩
    exact ⟨lo,Nat.le_of_dvd (by decide) div,div,e⟩

-- The smaller search indexes by d = 7560 / (n+1).
theorem nine_index (n : Nat) (h : NineCandidate n) :
    ∃ d : Fin 379, 0 < d.val ∧ d.val ∣ 7560 ∧ 7560 / d.val = n+1 := by
  obtain ⟨lo,d,e⟩ := h
  have bound : 20*d ≤ (n+1)*d := Nat.mul_le_mul_right _ (by omega)
  have pos : 0 < d := by
    by_cases z : d = 0
    · rw [z,Nat.mul_zero] at e; contradiction
    · omega
  exact ⟨⟨d,by omega⟩,pos,⟨n+1,e.trans (Nat.mul_comm _ _)⟩,e.symm ▸
    Nat.mul_div_cancel (n+1) pos⟩

-- All remaining counts use exact natural number arithmetic.
set_option maxHeartbeats 4000000 in
private theorem test_rows : ∀ d : Fin 379, 0 < d.val → d.val ∣ 7560 →
    let n := 7560/d.val-1
    nineCount n = 2^(nineCount n).log2 → n = 19 := by
  decide +kernel

theorem nine_iff (n : Nat) : Extra n 9 ↔ n = 19 := by
  constructor
  · intro h
    obtain ⟨cand,p⟩ := (nine_test n).mp h
    obtain ⟨d,pos,div,e⟩ := nine_index n cand
    have row := test_rows d pos div
    rw [e,Nat.add_sub_cancel] at row
    exact row p
  · rintro rfl
    exact halfway 9

theorem nine_power_cases (n : Nat) :
    (∃ b : Nat, ((List.range 10).map (choose n)).sum = 2^b) ↔ n ≤ 9 ∨ n = 19 := by
  rw [← binomial_sum n 9]
  by_cases h : 9 < n
  · rw [← nine_iff, power_iff, and_iff_right h, or_iff_right (Nat.not_le.mpr h)]
  · have lo := Nat.le_of_not_gt h
    exact iff_of_true ⟨n,saturated _ _ lo⟩ (Or.inl lo)

theorem nineteen_prices :
    size 19 9 false = 262144 ∧ size 19 9 true = 262145 ∧
    (∀ b, Adequate 19 9 false b ↔ 18 ≤ b) ∧
    (∀ b, Adequate 19 9 true b ↔ 19 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := odd_half 9
  change ways 19 9 = 262144 at count
  refine ⟨by simp [size,count],by simp [size,count],?_,?_⟩
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem tenth_swap (xs : List Bool) (len : xs.length = 19) (h : 9 < weight xs) :
    wire 9 xs = 262144 ∧ receive 19 9 (wire 9 xs) = .overflow := by
  rw [wire,(overflow_iff 9 xs).mpr h,len,code]
  have count : ways 19 9 = 262144 := (odd_half 9).1
  rw [count]
  simp [receive,size,readCode,count]

#print axioms along_exact
#print axioms nine_count
#print axioms nine_test
#print axioms nine_index
#print axioms nine_iff
#print axioms nine_power_cases
#print axioms nineteen_prices
#print axioms tenth_swap
end Window.Warning

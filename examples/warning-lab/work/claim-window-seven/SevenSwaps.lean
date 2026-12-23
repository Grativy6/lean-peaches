import FiveSwaps

/- Seven changed runs. Keep the original definitions of the report and
   its width. Only the Lean toolchain and the five prior modules are used. -/
namespace Window.Warning
open Window.K

-- Group the eight binomial coefficients in consecutive pairs.
def sevenR (n : Nat) := 105 + 35*choose n 2 + 21*choose n 4 + 15*choose n 6

theorem seven_factor (n : Nat) : 105 * ways n 7 = (n+1) * sevenR n := by
  have a := five_factor n
  have b := adjacent n 6
  rw [increment n 6,increment n 5]
  unfold cofactor at a
  unfold sevenR
  grind

-- Put x = n+1. Split the even and odd powers to avoid Nat subtraction.
def evenPart (x : Nat) := x^6 + 217*x^4 + 3934*x^2 + 8448
def oddPart (x : Nat) := 21*x^5 + 1155*x^3 + 6384*x

theorem seven_expand (n : Nat) :
    48 * sevenR n + oddPart (n+1) = evenPart (n+1) := by
  have a := adjacent n 0
  have b := adjacent n 1
  have c := adjacent n 2
  have d := adjacent n 3
  have e := adjacent n 4
  have f := adjacent n 5
  have base : choose n 0 = 1 := by rw [choose]
  unfold sevenR oddPart evenPart
  grind

theorem seven_large (n : Nat) (lo : 15 ≤ n) : 1680 < sevenR n := by
  have h : 2 * choose n 2 + n = n*n := by
    have a := adjacent n 0
    have b := adjacent n 1
    have base : choose n 0 = 1 := by rw [choose]
    grind
  have le : 15*n ≤ n*n := Nat.mul_le_mul_right _ lo
  unfold sevenR
  omega

-- On all multiples of 32 the nonconstant terms vanish modulo 512.
theorem seven_residue (n : Nat) (h : 32 ∣ n+1) : sevenR n % 32 = 16 := by
  have eq := seven_expand n
  unfold oddPart evenPart at eq
  obtain ⟨u,hu⟩ := h
  rw [hu] at eq
  simp only [Nat.mul_pow,←Nat.mul_assoc] at eq
  omega

-- If the report were full, both factors would divide 105 times a power of two.
theorem seven_divisor (n : Nat) (h : Extra n 7) : n+1 ∣ 1680 := by
  have lo : 15 ≤ n := lower_half _ _ h
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
  have eq := seven_factor n
  rw [p] at eq
  have cap : ¬2^(4+1) ∣ n+1 := by
    intro high
    have rem := seven_residue n high
    have low : ¬2^(4+1) ∣ sevenR n := by change ¬32 ∣ sevenR n; omega
    have right : sevenR n ∣ 105 * 2^b := ⟨n+1,eq.trans (Nat.mul_comm _ _)⟩
    have le := Nat.le_of_dvd (by decide : 0 < 105 * 2^4) (trim_twos right low)
    have gt := seven_large _ lo
    omega
  exact trim_twos (m := 105) (b := b) (d := 4) ⟨sevenR n,eq⟩ cap

def SevenCandidate (n : Nat) : Prop := 15 ≤ n ∧ n+1 ∣ 1680
instance (n : Nat) : Decidable (SevenCandidate n) := by unfold SevenCandidate; infer_instance

theorem seven_necessary (n : Nat) (h : Extra n 7) : SevenCandidate n :=
  ⟨lower_half _ _ h,seven_divisor _ h⟩

-- The complementary divisor is at most 105. This is a bound on a
-- certificate obtained from the hypothesis, never an input cutoff.
theorem seven_index (n : Nat) (h : SevenCandidate n) :
    ∃ d : Fin 106, 0 < d.val ∧ d.val ∣ 1680 ∧ 1680 / d.val = n+1 := by
  obtain ⟨lo,d,e⟩ := h
  have bound : 16*d ≤ (n+1)*d := Nat.mul_le_mul_right _ (by omega)
  have pos : 0 < d := by
    by_cases z : d = 0
    · rw [z,Nat.mul_zero] at e; contradiction
    · omega
  exact ⟨⟨d,by omega⟩,pos,⟨n+1, e.trans (Nat.mul_comm _ _)⟩,e.symm ▸
    Nat.mul_div_cancel (n+1) pos⟩

def countAt (x : Nat) := x * (evenPart x - oddPart x) / 5040

theorem seven_count (n : Nat) : ways n 7 = countAt (n+1) := by
  unfold countAt
  rw [←seven_expand, Nat.add_sub_cancel]
  have eq : (n+1)*(48*sevenR n) = ways n 7 * 5040 := by
    have := seven_factor n
    grind
  rw [eq,Nat.mul_div_cancel _ (by decide)]

def pairClear (m : Nat) : Prop := m.testBit 9 = false ∧ m.testBit 11 = false
instance (m : Nat) : Decidable (pairClear m) := by unfold pairClear; infer_instance

theorem seven_pair (n : Nat) (h : SevenCandidate n) :
    pairClear (ways n 7) ↔ n = 15 ∨ n = 41 := by
  have tab : ∀ d : Fin 106, 0 < d.val → d.val ∣ 1680 →
      (pairClear (countAt (1680/d.val)) ↔ 1680/d.val = 16 ∨ 1680/d.val = 42) := by
    decide +kernel
  obtain ⟨d,pos,div,e⟩ := seven_index _ h
  have q := tab d pos div
  rw [e, ←seven_count] at q
  exact q.trans (by omega)

theorem seven_iff (n : Nat) : Extra n 7 ↔ n = 15 := by
  constructor
  · intro h
    have cand := seven_necessary n h
    have lo : 15 ≤ n := cand.1
    have big : 2^14 ≤ ways n 7 := by
      obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le lo
      rw [eq]
      clear eq
      induction d with
      | zero => exact Nat.le_of_eq (odd_half 7).1.symm
      | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (grows (15+k) 7 (by decide)))
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
    rw [p] at big
    have zero : 16384 ∣ ways n 7 := by
      rw [p]
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp big)
    have bits : pairClear (ways n 7) := by
      simp only [pairClear,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
      omega
    rcases (seven_pair n cand).mp bits with eq|rfl
    · exact eq
    · rw [seven_count] at zero
      exact False.elim ((by decide : ¬16384 ∣ countAt 42) zero)
  · rintro rfl
    exact halfway 7

-- Powers also occur when there are too few runs for an eighth change.
theorem seven_power_cases (n : Nat) :
    (∃ b : Nat, ((List.range 8).map (choose n)).sum = 2^b) ↔ n ≤ 7 ∨ n = 15 := by
  rw [← binomial_sum n 7]
  by_cases h : 7 < n
  · rw [← seven_iff, power_iff, and_iff_right h, or_iff_right (Nat.not_le.mpr h)]
  · have lo := Nat.le_of_not_gt h
    exact iff_of_true ⟨n,saturated _ _ lo⟩ (Or.inl lo)

theorem fifteen_prices :
    size 15 7 false = 16384 ∧ size 15 7 true = 16385 ∧
    (∀ b, Adequate 15 7 false b ↔ 14 ≤ b) ∧
    (∀ b, Adequate 15 7 true b ↔ 15 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := odd_half 7
  change ways 15 7 = 16384 at count
  refine ⟨by simp [size,count],by simp [size,count],?_,?_⟩
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem eighth_swap (xs : List Bool) (len : xs.length = 15) (h : 7 < weight xs) :
    wire 7 xs = 16384 ∧ receive 15 7 (wire 7 xs) = .overflow := by
  rw [wire, (overflow_iff 7 xs).mpr h, len, code]
  have count : ways 15 7 = 16384 := (odd_half 7).1
  rw [count]
  simp [receive,size,readCode,count]

#print axioms seven_factor
#print axioms seven_expand
#print axioms seven_large
#print axioms seven_residue
#print axioms seven_divisor
#print axioms seven_necessary
#print axioms seven_index
#print axioms seven_count
#print axioms seven_pair
#print axioms seven_iff
#print axioms seven_power_cases
#print axioms fifteen_prices
#print axioms eighth_swap

end Window.Warning

import BinaryEquivalent

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Expansion Seven Finset

variable {i j s b m x : ℕ}

def shiftPayment (i b j : ℕ) :=
  (2:ℚ)^(j+b+1)/(((j:ℚ)+b+2)^b*((i:ℚ)-(j+b+1:ℕ)))

theorem side_cost (side : b ≤ 1) (j : ℕ) :
    ∃ v : ℕ, Exact (((j:ℚ)+b+2)^b) v ∧ v ≤ Nat.log 2 (j+b+1+1) ∧
      v+1 ≤ j+b+1 ∧ (2 ≤ j → v+3 ≤ j+b+1) := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact ⟨0,by simpa using one_exact,by omega,by omega,by omega⟩
  obtain ⟨v,le,price⟩ := positive_price (j+1+1)
  have eq : Exact (((j:ℚ)+↑(1:ℕ)+2)^(1:ℕ)) v := by
    convert price using 1
    push_cast
    ring
  have bound := Lift.log_bound (show 0 < j+1+1+1 by omega)
  refine ⟨v,eq,le,by omega,?_⟩
  intro low
  by_cases small : j=2
  · subst j
    have : Exact (5:ℚ) 0 := by convert odds_exact 2 using 1;norm_num [denom]
    have val := price.unique (by convert this using 1;norm_num : Exact _ 0)
    omega
  have old (n : ℕ) (hi : 6 ≤ n) : Nat.log 2 n +4 ≤ n := by
    by_cases early : n<8
    · have := Nat.log_lt_of_lt_pow (by omega : n≠0) (by omega : n < 2^3)
      omega
    have := two_spare n (by omega)
    omega
  have := old (j+1+1+1) (by omega)
  omega

theorem payment_price (side : b ≤ 1) (small : i-b-1 < 2^(s+1))
    (mem : j ∈ range (i-b-1)) :
    High (shiftPayment i b j) (1-(s:ℤ)) ∧
    (2 ≤ j → High (shiftPayment i b j) (3-(s:ℤ))) := by
  have left := mem_range.mp mem
  have live : j+b+1 < i := by omega
  obtain ⟨d,le,cost⟩ := natural_difference (show i-(j+b+1) ≠ 0 by omega)
  have diff : Exact ((i:ℚ)-(j+b+1:ℕ)) d := by
    simpa only [Nat.cast_sub live.le,Nat.cast_zero,sub_zero] using cost
  rw [max_eq_left (by omega : 0 ≤ i-(j+b+1))] at le
  have hi := le.trans_lt (Nat.log_lt_of_lt_pow (by omega)
    (by omega : i-(j+b+1)<2^(s+1)))
  obtain ⟨v,den,_,short,more⟩ := side_cost side j
  have h := ((exact_two (j+b+1)).div (den.mul diff)).high
  exact ⟨h.of_le (by omega),fun large => h.of_le (by have := more large;omega)⟩

theorem before_price (side : b ≤ 1) (small : i-b-1 < 2^(s+1)) :
    High (adjustment b i) (1-(s:ℤ)) :=
  High.sum fun _ h => (payment_price side small h).1

theorem base_price (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (side : b ≤ 1) :
    High (2^s*shortPrice b i - 2^s*(harmonic (i-b-1)-adjustment b i)) 4 := by
  rw [← mul_sub]
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simp [shortPrice,even_reduction,High]
  exact short_order large base last

def debit (i b s : ℕ) := if i ≤ 2^s+b then 1 else 0

theorem harmonic_level (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (side : b ≤ 1) :
    2^(s-debit i b s) ≤ i-b-1 ∧ i-b-1 < 2^(s-debit i b s+1) := by
  unfold debit
  split
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    have room := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ s-1)
    have eq : 2^(s-1)*2=2^s := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  rw [Nat.sub_zero]
  omega

theorem exact_short (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (side : b ≤ 1) :
    Exact (2^s*shortPrice b i) (debit i b s) := by
  obtain ⟨first,top⟩ := harmonic_level large base last side
  have unit := harmonic_exact first top
  have force := before_price side top
  have pay := unit.add (force.neg.of_le (by omega))
  have exactC : Exact (2^s*(harmonic (i-b-1)-adjustment b i)) (debit i b s) := by
    rw [sub_eq_add_neg]
    convert (exact_two s).mul pay using 1
    unfold debit
    split <;> omega
  have extra := base_price large base last side
  have bound : (debit i b s:ℤ)+1 ≤ 4 := by unfold debit;split <;> omega
  simpa only [add_sub_cancel] using exactC.add (extra.of_le bound)

theorem exact_price (late : 28 ≤ m) (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (le : s ≤ m.log2) (side : b ≤ 1) :
    Exact (priceAt m.log2 s b i) (debit i b s) := by
  have big := (Nat.pow_le_pow_right (by decide : 0 < 2) large).trans base
  have near := stable late big last le side
  have fee := exact_short large base last side
  have bound : (debit i b s:ℤ)+1 ≤ m := by unfold debit;split <;> omega
  simpa only [add_sub_cancel] using fee.add (near.of_le bound)

end Stripes.Binary

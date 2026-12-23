import BinaryPrice
import BinaryHarmonic

noncomputable section
namespace Stripes.Binary
open Center Slide Seven SquareTest Expansion Finset

variable {b i s j m p : ℕ}

def atOne (i : ℕ) :=
  ∑ j ∈ range (i-1), (2:ℚ)^(j+1)/(((j:ℚ)+2)*((i:ℚ)-(j+1:ℕ)))

def adjustment (b i : ℕ) :=
  ∑ j ∈ range (i-b-1), (2:ℚ)^(j+b+1)/
    (((j:ℚ)+b+2)^b*((i:ℚ)-(j+b+1:ℕ)))

theorem drop_one (big : 2 ≤ i) :
    atOne i=1/((i:ℚ)-1)+adjustment 1 i := by
  rw [atOne]
  conv_lhs => rw [show i-1=i-1-1+1 by omega,sum_range_succ']
  rw [add_comm,adjustment]
  congr 1
  · norm_num
    have ne : (i:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : i ≠ 1))
    field_simp
  apply sum_congr rfl
  intro j _
  push_cast
  ring

theorem compensate (big : 2 ≤ i) : (i+1:ℚ)*atOne i=part i+U i/2-1 := by
  have piece : U i/2-1=∑ j ∈ range (i-1), (2:ℚ)^(j+1)/((j:ℚ)+2) := by
    unfold U
    conv_lhs => rw [show i=i-1+1 by omega,sum_range_succ']
    rw [add_div,sum_div]
    norm_num
    apply sum_congr rfl
    intro j _
    rw [pow_succ _ (j+1)]
    ring
  rw [add_sub_assoc,piece,atOne,part,V,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j mem
  have low := mem_range.mp mem
  have nz : (i:ℚ)-(j+1:ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : i ≠ j+1))
  push_cast at nz ⊢
  field_simp
  ring

theorem odd_reduction (big : 2 ≤ i) :
    oddPart i=harmonic (i-1-1) - adjustment 1 i - 1 +
      U i/(2*((i:ℚ)+1))+2^i/((i:ℚ)+1)^2 := by
  have eq := compensate big
  rw [drop_one big] at eq
  have nz : (1:ℚ) < i := by exact_mod_cast (by omega : 1 < i)
  have nonzero := sub_ne_zero.mpr nz.ne'
  have step : harmonic (i-1)=harmonic (i-1-1)+1/((i:ℚ)-1) := by
    conv_lhs => rw [show i-1=i-1-1+1 by omega,peel]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
  rw [oddPart,step]
  have pos : 0 < (i:ℚ) := by linarith
  field_simp at eq ⊢
  linear_combination (i+1:ℚ)*eq

theorem even_reduction (i : ℕ) : evenPart i=harmonic (i-0-1)-adjustment 0 i := by
  simp [evenPart,adjustment,part,V]

theorem short_order (large : 4 ≤ s) (base : 2^s ≤ i) (last : i < 2^(s+1)) :
    High (2^s*(oddPart i-(harmonic (i-1-1)-adjustment 1 i))) 4 := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have room (r : ℕ) (high : 4 ≤ r) : 4*r ≤ 2^r := by
    induction r,high using Nat.le_induction with
    | base => decide
    | succ r _ ih => rw [pow_succ];omega
  have ample := room _ large
  obtain ⟨v,lim,den⟩ := positive_price i
  have cap := lim.trans ((Nat.log_mono_right (show i+1 ≤ 2^(s+1) by omega)).trans
    (Nat.log_pow (by decide) _).le)
  have goal := (exact_two s).high
  have one : Exact (2:ℚ) 1 := by simpa using exact_two 1
  have mid := goal.mul ((short_price (by omega : 16 ≤ i)).div (one.mul den))
  have endTerm := goal.mul ((exact_two i).high.div den.sq)
  have start := (goal.neg.of_le (by omega : (4:ℤ) ≤ s))
  have all := (start.add (mid.of_le (by omega))).add (endTerm.of_le (by omega))
  rw [odd_reduction (by omega)]
  convert all using 1
  ring

end Stripes.Binary

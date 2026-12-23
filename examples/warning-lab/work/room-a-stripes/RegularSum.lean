import OuterSlope

noncomputable section
namespace Stripes.SquareTest
open Center Slide Finset
open Moments (high_int)

variable {a b i j N m g J : ℕ}

def velocity (b i J : ℕ) :=
  ∑ j ∈ (range (J+1)).erase i, slopeWeight b j/((i:ℚ)-j)

def oldSquare (b i : ℕ) :=
  ∑ j ∈ range (b+1), (w b j:ℚ)/((i:ℚ)-j)^2

theorem pad (lo : b < i) (start : i ≤ J) :
    oldSquare b i=∑ j ∈ (range (J+1)).erase i, (w b j:ℚ)/((i:ℚ)-j)^2 := by
  apply sum_subset
  · intro j mem
    rw [mem_erase,mem_range_succ_iff]
    have := mem_range_succ_iff.mp mem
    omega
  intro j _ miss
  rw [mem_range_succ_iff] at miss
  simp [w,Nat.choose_eq_zero_of_lt (by omega : b < j)]

theorem velocity_price (b : ℕ) (start : i ≤ J) (small : J < 2^g) :
    High (velocity b i J) (-(g:ℤ)) := by
  apply High.sum
  intro j mem
  obtain ⟨ne,inside⟩ := mem_erase.mp mem
  have le := mem_range_succ_iff.mp inside
  obtain ⟨q,low,price⟩ := natural_difference ne.symm
  have := low.trans_lt (Nat.log_lt_of_lt_pow (by omega) (by omega : max i j < 2^g))
  exact ((slope_price b j).div price).of_le (by omega)

theorem fractional_identity {X Y Z A B U V : ℚ} (nz : X ≠ 0) (live : Y ≠ 0)
    (same : Y=X+Z) :
    B/Y-A/X-(U*(V/X)-Z*(A/X^2)) =
      (B-A-U*V)/Y-Z*U*V/(Y*X)+Z^2*A/(Y*X^2) := by
  field_simp
  rw [same]
  ring

theorem regular_term (low : b ≤ 1) (start : i ≤ J) (small : J < 2^g) (past : g ≤ m)
    (positive : 0 < N) (dv : 2^m ∣ N) (near : (2:ℤ)^m ∣ (a:ℤ)-i)
    (off : j ∈ (range (J+1)).erase i) :
    High ((w (N+b) j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((i:ℚ)-j)-
      (N*(slopeWeight b j/((i:ℚ)-j))-((a:ℚ)-i)*((w b j:ℚ)/((i:ℚ)-j)^2)))
      (2*(m:ℤ)-3*g) := by
  obtain ⟨q,short,x,y⟩ := off_price start small past near off
  have n : High (N:ℚ) m := by
    rw [← Int.cast_natCast,high_int]
    exact_mod_cast dv
  have z := high_int.mpr near
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at z
  have index := (mem_range_succ_iff.mp (mem_erase.mp off).2).trans_lt small
  have first := (weight_error low index past positive dv).div y
  have next := (((z.mul n).mul (slope_price b j))).div (y.mul x)
  have square : High (((a:ℚ)-i)^2) ((m:ℤ)+m) := by rw [sq];exact z.mul z
  have last := (square.mul (int_high (w b j))).div (y.mul x.sq)
  rw [fractional_identity x.ne y.ne (by ring)]
  exact ((first.of_le (by omega)).sub (next.of_le (by omega))).add (last.of_le (by omega))

theorem regular (low : b ≤ 1) (before : b < i) (start : i ≤ J) (small : J < 2^g)
    (past : g ≤ m) (positive : 0 < N) (dv : 2^m ∣ N) (near : (2:ℤ)^m ∣ (a:ℤ)-i) :
    High (rest a (N+b) J i-rest i b J i-
      (N*velocity b i J-((a:ℚ)-i)*oldSquare b i)) (2*(m:ℤ)-3*g) := by
  rw [rest,rest,velocity,pad before start,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_sub_distrib,← sum_sub_distrib]
  exact High.sum (fun _ off => regular_term low start small past positive dv near off)

end Stripes.SquareTest

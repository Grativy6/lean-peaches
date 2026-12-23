import EvenTransfer

noncomputable section
namespace Stripes.Left
open Seven Center SquareTest Slide

variable {m n z i j r : ℕ}

theorem change_price (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) :
    High ((z:ℚ)-n) m :=
  (near.of_le (by omega)).sub (power_div pay)

theorem drift_price (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (factor : 2^r ∣ j.factorial) (enough : j+2+r ≤ m) :
    High (drift n z (j+2)) ((m:ℤ)+(j+2+r:ℕ)) := by
  have diff := change_price pay near
  have bound := drift_linear _ _ diff j
  have unit : High (-4:ℚ) 2 := by convert (exact_two 2).high.neg using 1;norm_num
  have leading := ((unit.mul diff).mul (exact_two j).high).mul (power_div factor)
  have both := (bound.of_le (by omega : (m:ℤ)+(j+2+r:ℕ) ≤ 2*m)).add (leading.of_le (by omega))
  rwa [sub_add_cancel] at both

theorem gain_price (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (large : 1 ≤ i) (factor : 2^r ∣ i-1) (enough : r ≤ m) : High (gain n z i) r := by
  have diff := change_price pay near
  have paid := (power_div factor).neg
  rw [Nat.cast_sub large,Nat.cast_one] at paid
  convert (diff.neg.of_le (by omega : (r:ℤ) ≤ m)).add paid using 1
  unfold gain
  ring

theorem five_bottom (late : 28 ≤ m) (near : High (z:ℚ) ((m:ℤ)+5)) :
    High (bottom z 5) ((m:ℤ)+8) := by
  have f (j r : ℕ) (ok : r ≤ 2) (factor : 2^r ∣ j) : High ((z:ℚ)+j) r :=
    (near.of_le (by omega)).add (power_div factor)
  have a := (f 1 0 (by decide) (by decide)).mul near
  have b := (f 2 1 (by decide) (by decide)).mul a
  have c := (f 3 0 (by decide) (by decide)).mul b
  have d := (f 4 2 (by decide) (by decide)).mul c
  have e := (f 5 0 (by decide) (by decide)).mul d
  exact e.of_le (by omega)

theorem seven_bottom (late : 28 ≤ m) (near : High (z:ℚ) ((m:ℤ)+7)) :
    High (bottom z 7) ((m:ℤ)+11) := by
  have start := five_bottom (m:=m+2) (by omega) (near.of_le (by omega))
  have h : High ((z:ℚ)+6) 1 := (near.of_le (by omega)).add
    (by simpa using power_div (by decide : 2^1 ∣ 6))
  have j : High ((z:ℚ)+7) 0 := (near.of_le (by omega)).add (by simpa using nat_high 7)
  rw [bottom,bottom]
  push_cast
  exact (j.mul (h.mul start)).of_le (by omega)

theorem five_move (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) :
    High (gain n z 5) 1 ∧ High (gain n z 5 * drift n z 5) ((m:ℤ)+8) := by
  have a := gain_price pay near (by decide : 1 ≤ 5) (by decide : 2^2 ∣ 5-1) (by omega)
  have b := drift_price pay near (by decide : 2^1 ∣ (3:ℕ).factorial) (by omega)
  exact ⟨a.of_le (by decide),(a.mul b).of_le (by omega)⟩

theorem seven_move (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) :
    High (gain n z 7) 1 ∧ High (gain n z 7 * drift n z 7) ((m:ℤ)+11) := by
  have a := gain_price pay near (by decide : 1 ≤ 7) (by decide : 2^1 ∣ 7-1) (by omega)
  have b := drift_price pay near (by decide : 2^3 ∣ (5:ℕ).factorial) (by omega)
  exact ⟨a.of_le (by decide),(a.mul b).of_le (by omega)⟩

end Stripes.Left

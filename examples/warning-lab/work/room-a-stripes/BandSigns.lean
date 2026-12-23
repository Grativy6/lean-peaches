import BandCost
import SevenWord

namespace Stripes.Binary
open Seven

variable {m j x u d n : ℕ} {D : Finset ℕ}

theorem small_bit (tiny : u < 2^j) (same : (2:ℤ)^(j+1) ∣ (x:ℤ)-u) :
    x.testBit j=false := by
  have eq : u ≡ x [MOD 2^(j+1)] := Nat.modEq_iff_dvd.mpr (by simpa using same)
  have read := congrArg (fun k : ℕ => k.testBit j) (show u % 2^(j+1)=x % 2^(j+1) from eq)
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_lt_two_pow tiny] using read.symm

theorem reflected_bit (pos : 0 < u) (tiny : u < 2^j) (opposite : (2:ℤ)^(j+1) ∣ (x:ℤ)+u) :
    x.testBit j=true := by
  have div : 2^(j+1) ∣ x+u := by exact_mod_cast opposite
  have eq := Nat.mod_eq_zero_of_dvd div
  have range := Nat.mod_lt x (Nat.two_pow_pos (j+1))
  have high : u < 2^(j+1) := tiny.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.add_mod,Nat.mod_eq_of_lt high] at eq
  have floor := Nat.le_of_dvd (by omega : 0 < x%2^(j+1)+u) (Nat.dvd_iff_mod_eq_zero.mpr eq)
  have step : 2^(j+1)=2^j*2 := Nat.pow_succ _ _
  have slot : x%2^(j+1)/2^j=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have bit : (x%2^(j+1)).testBit j=true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,slot];decide
  simpa [Nat.testBit_mod_two_pow] using bit

theorem square_odd (deep : 1 ≤ n) (paid : 2^n ∣ squareForm u) :
    ¬(2:ℤ) ∣ (u:ℤ) := by
  have base : 2 ∣ squareForm u := dvd_trans
    (by simpa only [pow_one] using pow_dvd_pow (2:ℕ) deep) paid
  intro even
  have even' : 2 ∣ u := by exact_mod_cast even
  have bad : 2 ∣ 45045 := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_right even' (16368508691*u))).mpr base
  exact absurd bad (by decide)

theorem same_square (left : 2^(n+1) ∣ squareForm x) (right : 2^(n+1) ∣ squareForm u) :
    (2:ℤ)^n ∣ (x:ℤ)-u ∨ (2:ℤ)^n ∣ (x:ℤ)+u := by
  have a := square_odd (by omega) left
  have b := square_odd (by omega) right
  have first : (2:ℤ)^(n+1) ∣ (squareForm x:ℤ) := by exact_mod_cast left
  have next : (2:ℤ)^(n+1) ∣ (squareForm u:ℤ) := by exact_mod_cast right
  apply (two_signs a b).mp
  apply (cancel_odd (by decide : ¬(2:ℤ) ∣ 16368508691)).mp
  convert dvd_sub first next using 1
  unfold squareForm
  push_cast
  ring

/-- Every tested position is zero for one sign and one for the other.
    The sign is common to the whole window. -/
theorem uniform_bits (depth : 1 ≤ d) (square : 2^d ∣ squareForm x)
    (price : 2^(bandHi m+1) ∣ squareForm u)
    (live : 0 < u) (small : u < 2^bandLo m) :
    ∃ c : Bool, ∀ j, bandLo m ≤ j → j < bandHi m → j+2 ≤ d → x.testBit j=c := by
  let r := min (d-1) (bandHi m)
  have a : 2^(r+1) ∣ squareForm x := dvd_trans
    (pow_dvd_pow _ (by unfold r;omega)) square
  have b : 2^(r+1) ∣ squareForm u := dvd_trans
    (pow_dvd_pow _ (by unfold r;omega)) price
  rcases same_square a b with plus|minus
  · refine ⟨false,fun j lo hi enough => small_bit (u:=u)
      (small.trans_le (Nat.pow_le_pow_right (by decide) lo)) ?_⟩
    exact dvd_trans (pow_dvd_pow _ (by unfold r;omega)) plus
  refine ⟨true,fun j lo hi enough => reflected_bit live
    (small.trans_le (Nat.pow_le_pow_right (by decide) lo)) ?_⟩
  exact dvd_trans (pow_dvd_pow _ (by unfold r;omega)) minus

theorem no_small_square (depth : 1 ≤ d) (square : 2^d ∣ squareForm x)
    (valid : ∀ j ∈ D, j+2 ≤ d) (seen : mixed x m D) (live : 0 < u)
    (small : u < 2^bandLo m) : ¬2^(bandHi m+1) ∣ squareForm u := by
  intro price
  obtain ⟨c,bits⟩ := uniform_bits depth square price live small
  obtain ⟨j,mem,lo,hi,bit⟩ := seen (!c)
  have bad := (bits j lo hi (valid j mem)).symm.trans bit
  cases c <;> contradiction

end Stripes.Binary

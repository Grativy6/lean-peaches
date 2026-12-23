import CenterTurn
import Borrow

noncomputable section
namespace Stripes.Center
open Finset

def τ (b : ℕ) := ((2*b).choose b).factorization 2

variable {b k i q u : ℕ}

/-- Cancellation of the factor k-b in the shifted odd term. -/
theorem odd_factors (lo : 2*b+1 ≤ k) :
    k.choose (2*b+1)*((2*b+1)*(2*b).choose b) =
      k.choose b*((k-b)*(k-b-1).choose b) := by
  have first := Nat.choose_mul_succ_eq (2*b) b
  rw [show 2*b+1-b=b+1 by omega,mul_comm _ (2*b+1)] at first
  rw [first,← mul_assoc,Nat.choose_mul (by omega : b ≤ 2*b+1),mul_assoc,
      show 2*b+1-b=b+1 by omega]
  have next := Nat.add_one_mul_choose_eq (k-b-1) b
  rw [show k-b-1+1=k-b by omega] at next
  rw [next]

theorem odd_price (lo : 2*b+1 ≤ k) :
    (k.choose (2*b+1)).factorization 2 + τ b =
    (k.choose b).factorization 2 + (k-b).factorization 2 + ((k-b-1).choose b).factorization 2 := by
  have eq := congrArg (fun n : ℕ => n.factorization 2) (odd_factors lo)
  have a := (Nat.choose_pos lo).ne'
  have x := (Nat.choose_pos (by omega : b ≤ k)).ne'
  have y := (Nat.choose_pos (by omega : b ≤ 2*b)).ne'
  have z := (Nat.choose_pos (by omega : b ≤ k-b-1)).ne'
  have kb : k-b ≠ 0 := by omega
  have pos : 2*b+1 ≠ 0 := by omega
  change (k.choose (2*b+1)*((2*b+1)*(2*b).choose b)).factorization 2 =
    (k.choose b*((k-b)*(k-b-1).choose b)).factorization 2 at eq
  rw [Nat.factorization_mul a (mul_ne_zero pos y),Nat.factorization_mul pos y,
    Nat.factorization_mul x (mul_ne_zero kb z),Nat.factorization_mul kb z,
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*b+1)] at eq
  unfold τ
  omega

theorem offset_cost (lo : i ≤ k) :
    Exact (Offset k i) (((2*k+1-i).factorization 2):ℤ) := by
  rw [Offset,← Nat.cast_sub (by omega : i ≤ 2*k+1)]
  exact ⟨by exact_mod_cast (by omega : 2*k+1-i ≠ 0),nat_cost _⟩

theorem odd_offset (lo : 2*b+1 ≤ k) :
    Exact (Offset k (2*b+1)) (((k-b).factorization 2:ℤ)+1) := by
  have h := offset_cost lo
  rw [show 2*k+1-(2*b+1)=2*(k-b) by omega,
    Nat.factorization_mul (by decide : 2≠0) (by omega : k-b ≠ 0),
    Finsupp.add_apply,Nat.prime_two.factorization_self,Nat.cast_add,Nat.cast_one,add_comm (1:ℤ)] at h
  exact h

theorem pole_lower (lo : i ≤ k) :
    High ((w k i:ℚ)/Offset k i) ((i:ℤ)-Nat.log 2 i-1) := by
  rcases Nat.even_or_odd i with even|⟨b,rfl⟩
  · have odd : ¬2 ∣ 2*k+1-i := by
      obtain ⟨j,h⟩ := even
      omega
    have h := (weight lo).div (offset_cost lo)
    rw [Nat.factorization_eq_zero_of_not_dvd odd] at h
    exact h.high.of_le (by omega)
  · have h := (weight lo).div (odd_offset lo)
    have cost := odd_price lo
    have le := (Nat.factorization_choose_le_log (n:=2*b) (p:=2) (k:=b)).trans
      (Nat.log_mono_right (by omega : 2*b ≤ 2*b+1))
    unfold τ at cost
    exact h.high.of_le (by omega)

theorem low_digit (dv : 2^q ∣ k-b) (part : b < 2^q) (inside : 2*b+1 ≤ k) :
    (k.choose b).factorization 2=0 := by
  by_cases zero : b=0
  · simp [zero]
  have lt := Nat.log_lt_of_lt_pow zero part
  have diff := choose_change b (k-b) q b dv
  rw [Nat.sub_add_cancel (by omega : b ≤ k),Nat.choose_self] at diff
  have divisor := dvd_trans (Nat.pow_dvd_pow _ (show Nat.log 2 b + 1 ≤ q from lt)) diff
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at divisor
  have pos := Nat.choose_pos (by omega : b ≤ k)
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem near_exact (dv : 2^q ∣ k-b) (part : b < 2^q) (inside : 2*b+1 ≤ k) :
    Exact ((w k (2*b+1):ℚ)/Offset k (2*b+1)) ((2*(b:ℤ)+1)-1-τ b) := by
  have first := low_digit dv part inside
  have high : ¬ 2 ∣ (k-b-1).choose b := by
    apply lower_bits_odd (le_refl q) _ _ part
    rwa [show k-b-1+1=k-b by omega]
  have price := odd_price inside
  rw [first,Nat.factorization_eq_zero_of_not_dvd high] at price
  have eq := (weight inside).div (odd_offset inside)
  convert eq using 1
  omega

end Stripes.Center

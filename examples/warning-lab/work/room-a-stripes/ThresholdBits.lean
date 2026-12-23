import LongPrefix

namespace Stripes.Expansion
open Window.K (ways)
open Slide Stride

variable {i j a b m p q k t v : ℕ}

/-- If i reaches a power of two, discounting the order of i+1
    cannot push it back across that boundary. -/
theorem stays_above (small : b ≤ 1) (low : 2 ≤ q) (hi : 2^q ≤ i)
    (price : 2^v ∣ ways i b) : 2^q+v ≤ i := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [start_zero] at price
    have := Nat.le_of_dvd (by decide : 0 < 1) price
    have := Nat.lt_two_pow_self (n:=v)
    omega
  rw [start_one] at price
  by_cases le : v ≤ q
  · have near := Nat.dvd_sub price (pow_dvd_pow 2 le)
    have := Nat.le_of_dvd (by omega : 0 < i+1-2^q) near
    have := Nat.lt_two_pow_self (n:=v)
    omega
  have big := Nat.le_of_dvd (Nat.succ_pos i) price
  have room : 2^q+v < 2^v := by
    have base (x : ℕ) (old : 2 ≤ x) : x+1 < 2^x := by
      induction x,old using Nat.le_induction with
      | base => decide
      | succ j l ih => rw [pow_succ];omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ v by omega)
    clear big price le
    induction d with
    | zero => rw [Nat.add_zero,pow_succ];have := base q low;omega
    | succ j ih =>
      rw [← Nat.add_assoc (q+1) j 1,pow_succ]
      have := Nat.two_pow_pos (q+1+j)
      omega
  omega

theorem ratio (le : j ≤ i) :
    (i+1)*2^j ≤ (j+1)*2^i := by
  induction i,le using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have up := Nat.mul_le_mul_right (2^j) (by omega : i+1+1 ≤ (i+1)*2)
    rw [pow_succ]
    nlinarith only [up,ih]

theorem discrete_difference (low : p ≤ m) (new : b < i) (above : i < a)
    (inside : a ≤ row b m t)
    (paid : (2:ℤ)^(2*m+i-p) ∣
      (ways i b:ℤ)*((a:ℤ)-i)-2^i*((row b m t:ℤ)-b)) :
    ∃ z u : ℕ, 0 < z ∧ 0 < u ∧ t = 2^(m-p)*z+u ∧
      2^i*u < ways i b*t := by
  have top : a-i < 2^m*t := by unfold row at inside;omega
  have strict : ways i b*(a-i) < 2^(m+i)*t := by
    rw [add_comm m i,pow_add,mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left top (Window.K.positive i b))
      (Nat.mul_le_mul_right _ (row_size new.le))
  have diff : 2^(m+i)*2^(m-p) ∣ 2^(m+i)*t-ways i b*(a-i) := by
    rw [← pow_add,show m+i+(m-p)=2*m+i-p by omega]
    have high := dvd_neg.mpr paid
    rw [neg_sub,← Nat.cast_sub above.le,show (row b m t:ℤ)-b=↑(2^m*t:ℕ) by
      simp [row],← Nat.cast_mul,show (2:ℤ)^i=↑((2:ℕ)^i) by norm_cast,← Nat.cast_mul,
      ← mul_assoc,← pow_add,add_comm i m] at high
    rw [← Nat.cast_sub strict.le] at high
    exact_mod_cast high
  obtain ⟨z,eq⟩ := diff
  have combined : 2^(m+i)*t = 2^(m+i)*(2^(m-p)*z)+ways i b*(a-i) := by
    rw [← mul_assoc,← eq,Nat.sub_add_cancel strict.le]
  have pos := Nat.mul_pos (Window.K.positive i b) (by omega : 0 < a-i)
  have greater : 2^(m-p)*z < t := Nat.lt_of_mul_lt_mul_left
    (show 2^(m+i)*(2^(m-p)*z) < 2^(m+i)*t by omega)
  have nz : 0 < z := by by_contra! bad;rw [Nat.eq_zero_of_le_zero bad,mul_zero] at eq;omega
  refine ⟨z,t-2^(m-p)*z,nz,by omega,by omega,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  rw [← mul_assoc,← pow_add,Nat.mul_sub,combined,add_tsub_cancel_left]
  have bound := Nat.mul_lt_mul_of_pos_left top (Window.K.positive i b)
  rwa [mul_left_comm (ways i b)] at bound

end Stripes.Expansion

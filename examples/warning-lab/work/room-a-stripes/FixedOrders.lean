import Borrow

namespace Stripes.Lift

variable {r u k B b : ℕ}

/-- The initial residue forces a borrow of length L-r in C(A-1,B). -/
theorem denominator_order (small : b < J r) (bound : B < 2^L r)
    (rem : B % 2^(r+1) = J r+b) :
    OrderTwo (L r-r) ((A r-1).choose B) := by
  have pos := J_pos r
  have xdv : 2^r ∣ (J r-1)+1 := by rw [Nat.sub_add_cancel pos];exact dvd_refl _
  have odd : ¬(2:ℤ) ∣ ((J r-1).choose b:ℤ) := by
    exact_mod_cast lower_bits_odd le_rfl xdv b small
  have h := forced_ge rem
  have pow : OrderTwo (L r) ((2^L r:ℕ):ℤ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow _
  have z := unique_borrow pow (forced_bit small rem) (r_lt_L r).le
    (by omega) (by unfold J at *;omega : J r-1 < 2^r) (by omega : b ≤ J r-1) odd
  rw [Nat.sub_add_cancel (by omega : b ≤ B),show J r-1+2^L r = A r-1 by unfold A;omega] at z
  exact z

/-- Later changes above bit u cannot alter the order of the weight at A. -/
theorem weight_order (small : b < J r) (bound : B < 2^L r)
    (rem : B % 2^(r+1) = J r+b) (low : L r ≤ u)
    (hi : k % 2^(u+1) = 2^u+B) :
    OrderTwo (A r+(u-L r)) (w k (A r)) := by
  have hb := forced_ge rem
  have hk := forced_ge hi
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) low
  have past : B < 2^u := bound.trans_le exp
  have ord : OrderTwo (L r) ((2^L r:ℕ):ℤ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow _
  have z := unique_borrow (forced_bit past hi) ord low exp bound
    (by unfold J;omega : J r ≤ B) (bit_choose small rem)
  rw [Nat.add_sub_of_le (by omega : B ≤ k)] at z
  exact (OrderTwo.signed_pow _).mul z

theorem inherit {k B u r b : ℕ} (rem : B % 2^(r+1) = J r+b)
    (low : L r ≤ u) (hi : k % 2^(u+1) = 2^u+B) :
    k % 2^(r+1) = J r+b := by
  have le := (r_lt_L r).trans_le low
  rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow _ (by omega : r+1 ≤ u+1)),hi,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ le),zero_add,Nat.mod_mod,rem]

theorem special_weight (small : b < J r) (rem : k % 2^(r+1) = J r+b) :
    OrderTwo (J r) (w k (J r)) := by
  exact (OrderTwo.signed_pow _).mul (OrderTwo.unit (bit_choose small rem))

end Stripes.Lift

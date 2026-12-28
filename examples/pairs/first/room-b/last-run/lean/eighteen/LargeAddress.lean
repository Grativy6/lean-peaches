import OnlyEighteen
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

theorem rising (large : 2*k≤n) (le : j≤k) : n.choose j ≤ n.choose k := by
  induction k,le using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem capacity (large : 2*k≤n) :
    k.factorial*ways n k ≤ (k+1)*n^k := by
  have top : ways n k ≤ (k+1)*n.choose k := by
    rw [Window.Center.standard_count]
    calc
      _ ≤ ∑ _i∈range (k+1), n.choose k :=
        sum_le_sum fun _ hi => rising large (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  apply (Nat.mul_le_mul_left _ top).trans
  rw [mul_left_comm,←Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

theorem greater (good : Tight m) (big : 33<n) (e : ways n 16=2^b)
    (ok : 16*t≤m) : 5*2^t<n := by
  have base := later good big e
  have u := capacity (k:=16) (by omega : 2*16≤n)
  rw [e] at u
  apply (Nat.pow_lt_pow_iff_left (by decide : 16≠0)).mp
  apply (Nat.mul_lt_mul_left (by decide : 0<16+1)).mp
  rw [mul_pow,←pow_mul,mul_comm t,←mul_assoc]
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le (by decide : (16+1)*5^16<Nat.factorial 16)
      (Nat.pow_le_pow_right (by decide) (ok.trans base)) (Nat.two_pow_pos _)) u

theorem bits_at (good : Tight m) (hit : Extra n 16) (ne : n≠33) (ok : 16*t≤m) :
    t+3≤n.log2+1 := by
  have big : 33<n := by have := lower_half _ _ hit;omega
  obtain ⟨_,b,eq⟩ := (power_iff ..).mp hit
  have p := greater good big eq ok
  have bits : t+2 ≤ n.log2 := by
    apply (Nat.le_log2 (by omega : n≠0)).mpr
    rw [pow_add,mul_comm]
    exact (Nat.mul_le_mul_right _ (by decide : 2^2≤5)).trans p.le
  omega

theorem trillions (hit : Extra n 16) (ne : n≠33) :
    9025222055853≤n.log2+1 :=
  bits_at (t:=9025222055850) stage8 hit ne (by decide)

theorem only_33 (small : n.log2+1 ≤ 9025222055852) :
    Extra n 16 ↔ n=33 := by
  constructor
  · intro h
    by_contra ne
    exact (by decide : ¬9025222055853≤9025222055852) ((trillions h ne).trans small)
  rintro rfl
  exact halfway 16

theorem bytes (hit : Extra n 16) (ne : n≠33) :
    1128152756982 ≤ (n.log2+8)/8 := by
  have := trillions hit ne
  omega

end Window.Exponents

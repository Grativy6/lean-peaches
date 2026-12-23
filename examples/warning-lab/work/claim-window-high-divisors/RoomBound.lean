import BoundaryBit
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u k e x y r : ℕ}

theorem rebate_lower (d : ℕ) : 2*d ≤ rebate d + 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [rebate]
    by_cases h : d=0
    · subst d;decide
    omega

theorem eight_price (k : ℕ) (lo : 9≤k) : 2^3*(Nat.lcmUpto k*2)<4^k := by
  by_cases h : k≤11
  · interval_cases k <;> decide +kernel
  have := from_twelve k (by omega)
  have q := Nat.pow_pos (by decide : 0<4) (n:=k)
  omega

theorem room_bound (lo : 3≤u) (high : 2^u < k) (cost : e≤2*u-3) :
    2^e*(Nat.lcmUpto k*2) < 4^k := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<2) cost))
  rcases Nat.eq_or_lt_of_le lo with z|z
  · subst u;exact eight_price _ (by omega)
  let d := u-4
  have minK : 12*2^d ≤ k := by
    rw [show u=4+d by unfold d;omega,pow_add] at high
    omega
  have h := scale_lcm k d minK
  have a := rebate_lower d
  have s : 2*u-3≤6+rebate d := by unfold d at *;omega
  have b := Nat.mul_le_mul_right (Nat.lcmUpto k*2) (Nat.pow_le_pow_right (by decide : 0<2) s)
  rw [pow_add (2:ℕ) 6] at b
  have g : 2^(6:ℕ)*2^(rebate d)*(Nat.lcmUpto k*2) =
      128*(2^(rebate d)*Nat.lcmUpto k) := by ring
  rw [g] at b
  rw [mul_assoc] at h
  have q := Nat.pow_pos (by decide : 0<4) (n:=k)
  omega

/-- Odd multiplier at the top two-part, with only a size cap and a low count test. -/
def Qualifies (u r x : ℕ) := Odd x ∧
  2^u*x≤Nat.lcmUpto (allowance u r)*2 ∧
  2^(2*allowance u r)∣ways (row u x) (allowance u r)

theorem eligible (lo : 3≤u) (high : 0 < r) (ox : Odd x)
    (hit : Extra (row u x) (allowance u r)) : Qualifies u r x := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) lo
  have a : 2^u=2*2^(u-1) := by
    rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤u)]
  have odd : Odd (allowance u r) := ⟨2^(u-1)+r-1,by unfold allowance;omega⟩
  refine ⟨ox,?_,halfway_divides _ _ hit⟩
  have b := uniform_bound (by unfold allowance;omega) odd hit
  rwa [row_next _ ox.pos] at b

theorem within (lo : 3≤u) (pos : 0 < r) (h : Qualifies u r x) (cost : e≤2*u-3) :
    2^(u+e)*x < 2^(2*allowance u r) := by
  rw [pow_add,mul_right_comm,mul_comm _ (2^e),pow_mul]
  exact (Nat.mul_le_mul_left _ h.2.1).trans_lt
    (room_bound lo (by unfold allowance;omega) cost)

theorem unique_when (lo : 3≤u) (pos : 0 < r) (cap : 2*r≤2^u)
    (h : Qualifies u r x) (g : Qualifies u r y)
    (cost : e≤2*u-3) (law : Reacts u r x y e) : x=y := by
  have a := within lo pos h cost
  have b := within lo pos g cost
  have c := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ h.1.pos).trans_lt a)
  let d := 2*allowance u r-(u+e)
  have eq : u+e+d=2*allowance u r := Nat.add_sub_of_le c.le
  have v : x≡y [MOD 2^d] := by
    apply (resolution (by omega) cap h.1 g.1 law d).mp
    rw [tied,eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h.2.2 _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right g.2.2 _)).symm
  rw [←eq,pow_add (2:ℕ) (u+e)] at a b
  exact v.eq_of_lt_of_lt (Nat.lt_of_mul_lt_mul_left a) (Nat.lt_of_mul_lt_mul_left b)

end Window.High

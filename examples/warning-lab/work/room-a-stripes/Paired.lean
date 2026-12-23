import OutsideProduct

noncomputable section
namespace Stripes.Lift
open Polynomial

structure Pair (P : ℤ[X]) (h ε : ℕ) : Prop where
  top : Layer P h 2
  left : Layer (onDisk 0 1 P) (h+ε) 0
  right : Layer (onDisk 1 1 P) h 0

variable {x y z : ℤ} {h ε : ℕ}

theorem quad_layer (a : (2:ℤ)^h ∣ x) (b : (2:ℤ)^h ∣ y) (c : OrderTwo h z) :
    Layer (quad x y z) h 2 := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  obtain ⟨w,rfl,odd⟩ := c.factors
  have nz : red w ≠ 0 := mt (red_zero w).mp odd
  have deg : ((quad u v w).map red).natDegree = 2 := by
    simp only [quad,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X]
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_C_mul nz,natDegree_X_pow]
    · rw [natDegree_C_add,natDegree_C_mul nz,natDegree_X_pow]
      exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  refine ⟨quad u v w,?_,?_,deg⟩
  · simp only [quad,C_mul];ring
  · intro bad
    rw [bad,natDegree_zero] at deg
    contradiction

theorem quad_unit (a : OrderTwo h x) (b : (2:ℤ)^(h+1) ∣ y)
    (c : (2:ℤ)^(h+1) ∣ z) : Layer (quad x y z) h 0 :=
  ((scalar a).add_high (dvd_mul_of_dvd_left (_root_.map_dvd C b) X)).add_high
    (dvd_mul_of_dvd_left (_root_.map_dvd C c) (X^2))

theorem quad_zero (x y z : ℤ) :
    onDisk 0 1 (quad x y z) = quad x (2*y) (4*z) := by
  simp only [onDisk,quad,add_comp,C_comp,mul_comp,pow_comp,X_comp,
    Nat.cast_zero,map_zero,zero_add,pow_one,show (4:ℤ)=2*2 by decide,C_mul]
  ring

theorem quad_one (x y z : ℤ) :
    onDisk 1 1 (quad x y z) = quad (x+y+z) (2*y+4*z) (4*z) := by
  simp only [onDisk,quad,add_comp,C_comp,mul_comp,pow_comp,X_comp,
    Nat.cast_one,map_one,pow_one,show (4:ℤ)=2*2 by decide,C_mul,C_add,map_ofNat]
  ring

theorem quad_pair (digit : ε ≤ 1) (a : OrderTwo (h+ε) x) (b : OrderTwo (h+ε) y)
    (c : OrderTwo h z) : Pair (quad x y z) h ε := by
  have low : (2:ℤ)^h ∣ 2^(h+ε) := pow_dvd_pow _ (by omega)
  have y2 : (2:ℤ)^(h+ε+1) ∣ 2*y := by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) b.lower
  have z4 : (2:ℤ)^(h+ε+1) ∣ 4*z := by
    apply dvd_trans (pow_dvd_pow _ (by omega : h+ε+1 ≤ 2+h))
    rw [pow_add]
    exact mul_dvd_mul (by decide : (2:ℤ)^2 ∣ 4) c.lower
  have even : (2:ℤ)^(h+1) ∣ x+y := by
    rcases (show ε = 0 ∨ ε = 1 by omega) with rfl|rfl
    · apply cancel_units (x:=x) a
      rw [add_sub_cancel_left]
      exact b
    · exact dvd_add a.lower b.lower
  have shift := pow_dvd_pow (2:ℤ) (by omega : h+1 ≤ h+ε+1)
  constructor
  · exact quad_layer (dvd_trans low a.lower) (dvd_trans low b.lower) c
  · rw [quad_zero]
    exact quad_unit a y2 z4
  · rw [quad_one,add_comm (x+y)]
    exact quad_unit (c.add even) (dvd_trans shift (dvd_add y2 z4)) (dvd_trans shift z4)

end Stripes.Lift

import OrderSplit

noncomputable section
namespace Stripes.Seeds
open Polynomial Density

variable {P Q : ℤ[X]} {i v m n h : ℕ}

/-- A change of variable retains every unit at the highest odd
    coefficient. One binary digit then costs exactly m there. -/
theorem translated_top (live : Q.map red ≠ 0) (degree : (Q.map red).natDegree=m) (i : ℕ) :
    ¬(2:ℤ)^(m+1) ∣ (onDisk i 1 Q).coeff m := by
  have odd : ¬(2:ℤ) ∣ (taylor (i:ℤ) Q).coeff m := by
    rw [← red_zero,← coeff_map,map_taylor,← degree,coeff_taylor_natDegree]
    exact leadingCoeff_ne_zero.mpr live
  rw [onDisk_coeff,pow_one,pow_succ',mul_dvd_mul_iff_right (by simp : (2:ℤ)^m ≠ 0)]
  exact odd

theorem child_minimum (child : Layer (onDisk i 1 Q) v n) : n ≤ v := by
  obtain ⟨R,eq,nz,top⟩ := child
  by_contra! bad
  have extra : (2:ℤ)^(v+1) ∣ (onDisk i 1 Q).coeff n := by
    rw [onDisk_coeff,pow_one]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ bad) _
  rw [eq,coeff_C_mul,pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)] at extra
  exact leading_unit nz top extra

theorem child_strict (live : Q.map red ≠ 0) (degree : (Q.map red).natDegree=m)
    (child : Layer (onDisk i 1 Q) v n) (small : n < m) : v < m := by
  obtain ⟨R,eq,_,top⟩ := child
  have extra : (2:ℤ) ∣ R.coeff m := by
    rw [← red_zero,← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt (top.trans_lt small)
  by_contra! bad
  apply translated_top live degree i
  rw [eq,coeff_C_mul,pow_succ]
  exact mul_dvd_mul (pow_dvd_pow _ bad) extra

/-- For an integral polynomial of reduced degree m>0, when the child
    keeps all or none of m, one evaluation distinguishes the two. -/
theorem child_test (positive : 0 < m) (main : Layer P h m)
    (cases : degree2 (onDisk i 1 P)=0 ∨ degree2 (onDisk i 1 P)=m) :
    degree2 (onDisk i 1 P)=0 ↔ ¬(2:ℤ)^(h+m) ∣ P.eval (i:ℤ) := by
  obtain ⟨v,Cp⟩ := degree2_spec (disk_nonzero main.nonzero i 1)
  obtain ⟨Q,eq,live,degree⟩ := main
  have nz : Q ≠ 0 := fun h => live (by rw [h,Polynomial.map_zero])
  obtain ⟨u,Cq⟩ := degree2_spec (disk_nonzero nz i 1)
  obtain ⟨veq,deg⟩ := child_bound eq Cp Cq
  have ev : P.eval (i:ℤ)=(onDisk i 1 P).coeff 0 := by
    rw [onDisk_coeff,taylor_coeff_zero,pow_zero,mul_one]
  rw [ev]
  constructor
  · intro zero
    have short := child_strict live degree Cq (by omega)
    obtain ⟨R,hR,top,dg⟩ := Cp
    intro high
    have step := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : v+1 ≤ h+m)) high
    rw [hR,coeff_C_mul,pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)] at step
    exact leading_unit top (dg.trans zero) step
  · intro low
    rcases cases with zero|full
    · exact zero
    have := child_minimum Cq
    exact False.elim (low (dvd_trans (pow_dvd_pow _ (by omega : h+m ≤ v))
      ((C_dvd_iff_dvd_coeff _ _).mp Cp.divides 0)))

end Stripes.Seeds

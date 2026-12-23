import Degree

noncomputable section
namespace Stripes
open Polynomial

theorem degree2_zero : degree2 0 = 0 := by simp [degree2]

theorem degree2_scalar (P : ℤ[X]) (h : ℕ) :
    degree2 (C ((2:ℤ)^h)*P) = degree2 P := by
  by_cases hn : P = 0
  · simp [hn]
  obtain ⟨v,f,eq,nz,deg⟩ := degree2_spec hn
  apply Layer.degree (h:=h+v)
  exact ⟨f,by rw [eq,pow_add,C_mul,mul_assoc],nz,deg⟩

theorem onDisk_coeff (P : ℤ[X]) (a d j : ℕ) :
    (onDisk a d P).coeff j = (taylor (a:ℤ) P).coeff j * ((2:ℤ)^d)^j := by
  have t : onDisk a d P = (taylor (a:ℤ) P).comp (C ((2:ℤ)^d)*X) := by
    rw [onDisk,taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_comm (C (a:ℤ))]
  rw [t,comp_C_mul_X_coeff]

theorem leading_unit {Q : ℤ[X]} (nz : Q.map red ≠ 0)
    {j : ℕ} (eq : (Q.map red).natDegree=j) : ¬ (2:ℤ) ∣ Q.coeff j := by
  rw [← red_zero,← coeff_map,← eq,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr nz

theorem child_factor (P : ℤ[X]) (a : ℕ) :
    (X-C (red (a:ℤ))) ^ (degree2 (onDisk a 1 P)) ∣ P.map red := by
  by_cases empty : onDisk a 1 P=0
  · rw [empty,degree2_zero,pow_zero]; exact one_dvd _
  let m := degree2 (onDisk a 1 P)
  obtain ⟨v,Q,eq,nz,hq⟩ := degree2_spec empty
  have atN (j : ℕ) : (2:ℤ)^v*Q.coeff j = (taylor (a:ℤ) P).coeff j * (2:ℤ)^j := by
    rw [← coeff_C_mul,← eq,onDisk_coeff,pow_one]
  have le : m ≤ v := by
    by_contra! e
    have more : (2:ℤ)^(v+1) ∣ (2:ℤ)^v*Q.coeff m := by
      rw [atN]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ e) _
    rw [pow_succ,Int.mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)] at more
    exact leading_unit nz hq more
  have dv : X^m ∣ (taylor (a:ℤ) P).map red := by
    rw [X_pow_dvd_iff]
    intro j small
    have y : (2:ℤ)^(j+1) ∣ (2:ℤ)^j*(taylor (a:ℤ) P).coeff j := by
      rw [mul_comm,← atN]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (lt_of_lt_of_le small le)) _
    rw [pow_succ,Int.mul_dvd_mul_iff_left (by simp : (2:ℤ)^j ≠ 0)] at y
    rwa [coeff_map,red_zero]
  obtain ⟨R,hR⟩ := dv
  rw [taylor_apply,map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C] at hR
  have s := congrArg (fun f : F[X] => f.comp (X-C (red (a:ℤ)))) hR
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at s
  exact ⟨_,s⟩

theorem split_step (P : ℤ[X]) :
    degree2 (onDisk 0 1 P) + degree2 (onDisk 1 1 P) ≤ degree2 P := by
  by_cases ne : P=0
  · simp [ne,onDisk,degree2_zero]
  obtain ⟨v,Q,hq,nz,hdeg⟩ := degree2_spec ne
  have atC (a : ℕ) : degree2 (onDisk a 1 P) = degree2 (onDisk a 1 Q) := by
    rw [hq,onDisk,mul_comp,C_comp,degree2_scalar]
    rfl
  rw [atC 0,atC 1,← hdeg]
  have cop : IsCoprime (X-C (red (0:ℤ))) (X-C (red (1:ℤ))) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    simp
  have y := cop.pow.mul_dvd (child_factor Q 0) (child_factor Q 1)
  have h := natDegree_le_of_dvd y nz
  rw [natDegree_mul, natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,
    mul_one,mul_one] at h
  · exact h
  · exact pow_ne_zero _ (monic_X_sub_C _).ne_zero
  · exact pow_ne_zero _ (monic_X_sub_C _).ne_zero

theorem nesting (P : ℤ[X]) (a d i : ℕ) :
    onDisk i 1 (onDisk a d P)=onDisk (a+2^d*i) (d+1) P := by
  simp only [onDisk,comp_assoc,add_comp,C_comp,mul_comp,X_comp,pow_one]
  push_cast
  simp only [C_add,C_mul,C_pow]
  congr 1
  ring

theorem split (P : ℤ[X]) (a d : ℕ) :
    degree2 (onDisk a (d+1) P) + degree2 (onDisk (a+2^d) (d+1) P)
      ≤ degree2 (onDisk a d P) := by
  simpa only [nesting,mul_zero,mul_one,add_zero] using split_step (onDisk a d P)

end Stripes

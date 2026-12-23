import DiskCapacity

noncomputable section
namespace Stripes
open Polynomial

/-- No translated reduction has multiplicity exactly one above the
    normalized degree of its child. The first missing coefficient would
    force the coefficient immediately above it to disappear as well. -/
theorem skip_one {P : ℤ[X]} (ne : P ≠ 0) (a : ℕ)
    (extra : (X-C (red (a:ℤ)))^(degree2 (onDisk a 1 P)+1) ∣ P.map red) :
    (X-C (red (a:ℤ)))^(degree2 (onDisk a 1 P)+2) ∣ P.map red := by
  let m := degree2 (onDisk a 1 P)
  have vanish : X^(m+1) ∣ (taylor (a:ℤ) P).map red := by
    obtain ⟨R,hR⟩ := extra
    rw [taylor_apply,map_comp,hR,Polynomial.map_add,Polynomial.map_X,
        Polynomial.map_C,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    exact dvd_mul_right _ _
  have first := X_pow_dvd_iff.mp vanish m (Nat.lt_succ_self _)
  rw [coeff_map,red_zero] at first
  obtain ⟨v,Q,eq,nz,hq⟩ := degree2_spec (disk_nonzero ne a 1)
  have coeff (j : ℕ) : (2:ℤ)^v*Q.coeff j = (taylor (a:ℤ) P).coeff j * (2:ℤ)^j := by
    rw [← coeff_C_mul,← eq,onDisk_coeff,pow_one]
  have le : m+1 ≤ v := by
    by_contra! bad
    have more : (2:ℤ)^(v+1) ∣ (2:ℤ)^v*Q.coeff m := by
      rw [coeff,pow_succ']
      exact mul_dvd_mul first (pow_dvd_pow _ (by omega))
    rw [pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)] at more
    exact leading_unit nz hq more
  have above : (2:ℤ) ∣ Q.coeff (m+1) := by
    rw [← red_zero,← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt (by change (Q.map red).natDegree=m at hq;omega)
  have next : (2:ℤ) ∣ (taylor (a:ℤ) P).coeff (m+1) := by
    apply (mul_dvd_mul_iff_right (by simp : (2:ℤ)^(m+1) ≠ 0)).mp
    rw [← coeff,mul_comm (2:ℤ)]
    exact mul_dvd_mul (pow_dvd_pow _ le) above
  have dv : X^(m+2) ∣ (taylor (a:ℤ) P).map red := by
    apply X_pow_dvd_iff.mpr
    intro i lt
    by_cases h : i=m+1
    · rwa [h,coeff_map,red_zero]
    exact X_pow_dvd_iff.mp vanish i (by omega)
  obtain ⟨R,hR⟩ := dv
  rw [taylor_apply,map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C] at hR
  have s := congrArg (fun f : F[X] => f.comp (X-C (red (a:ℤ)))) hR
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at s
  exact ⟨_,s⟩

theorem binary_root_linear {P : F[X]} (degree : P.natDegree=1) :
    X-C (red (0:ℤ)) ∣ P ∨ X-C (red (1:ℤ)) ∣ P := by
  have nz : P ≠ 0 := by intro z;rw [z,natDegree_zero] at degree;contradiction
  have unit := leadingCoeff_ne_zero.mpr nz
  let z := -P.coeff 0 / P.leadingCoeff
  have root : X-C z ∣ P := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot,eq_X_add_C_of_degree_eq_one (p:=P) (by rw [degree_eq_natDegree nz,degree];rfl),
      eval_add,eval_mul,eval_C,eval_X,eval_C]
    rw [show P.leadingCoeff*z = -P.coeff 0 by exact mul_div_cancel₀ _ unit,neg_add_cancel]
  have low : z.val < 2 := ZMod.val_lt _
  have cases : z=red (0:ℤ) ∨ z=red (1:ℤ) := by
    rcases (show z.val=0 ∨ z.val=1 by omega) with e|e
    · left;simpa [e] using (ZMod.natCast_zmod_val z).symm
    · right;simpa [e] using (ZMod.natCast_zmod_val z).symm
  exact cases.elim (fun h => Or.inl (h ▸ root)) (fun h => Or.inr (h ▸ root))

theorem factors_bound {P : F[X]} (nz : P ≠ 0) {a b : ℕ}
    (left : (X-C (red (0:ℤ)))^a ∣ P) (right : (X-C (red (1:ℤ)))^b ∣ P) :
    a+b ≤ P.natDegree := by
  have cop : IsCoprime (X-C (red (0:ℤ))) (X-C (red (1:ℤ))) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    simp
  have h := natDegree_le_of_dvd (cop.pow.mul_dvd left right) nz
  rw [natDegree_mul, natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,
    mul_one,mul_one] at h
  · exact h
  · exact pow_ne_zero _ (monic_X_sub_C _).ne_zero
  · exact pow_ne_zero _ (monic_X_sub_C _).ne_zero

/-- A binary split cannot lose a single degree, for any integral
    polynomial. No hypothesis about its roots being simple is used. -/
theorem no_single_step (P : ℤ[X]) :
    degree2 P ≠ degree2 (onDisk 0 1 P) + degree2 (onDisk 1 1 P) + 1 := by
  by_cases empty : P=0
  · rw [empty,degree2_zero];omega
  obtain ⟨v,Q,hq,nz,hdeg⟩ := degree2_spec empty
  have ne : Q ≠ 0 := fun e => nz (by rw [e,Polynomial.map_zero])
  have atC (a : ℕ) : degree2 (onDisk a 1 P) = degree2 (onDisk a 1 Q) := by
    rw [hq,onDisk,mul_comp,C_comp,degree2_scalar];rfl
  rw [atC 0,atC 1,← hdeg]
  let l := X-C (red (0:ℤ))
  let r := X-C (red (1:ℤ))
  let u := degree2 (onDisk 0 1 Q)
  let w := degree2 (onDisk 1 1 Q)
  have cop : IsCoprime l r := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    simp
  have left : l^u ∣ Q.map red := child_factor Q 0
  have right : r^w ∣ Q.map red := child_factor Q 1
  obtain ⟨R,eq⟩ := cop.pow.mul_dvd left right
  have pl : l^u ≠ 0 := pow_ne_zero _ (monic_X_sub_C _).ne_zero
  have pr : r^w ≠ 0 := pow_ne_zero _ (monic_X_sub_C _).ne_zero
  have qr : R ≠ 0 := fun z => nz (by rw [eq,z,mul_zero])
  intro bad
  have t : R.natDegree=1 := by
    rw [eq,natDegree_mul (mul_ne_zero pl pr) qr,natDegree_mul pl pr,
      natDegree_pow,natDegree_pow,show l.natDegree=1 from natDegree_X_sub_C _,
      show r.natDegree=1 from natDegree_X_sub_C _,mul_one,mul_one] at bad
    exact Nat.add_left_cancel bad
  rcases binary_root_linear t with one|two
  · have dv : l^(u+1) ∣ Q.map red := by
      rw [eq,pow_succ,mul_assoc]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right one _)
    have high := factors_bound nz (skip_one ne 0 dv) right
    change degree2 (onDisk 0 1 Q)+2+degree2 (onDisk 1 1 Q) ≤ _ at high
    omega
  · have dv : r^(w+1) ∣ Q.map red := by
      rw [eq,pow_succ,mul_comm (l^u),mul_assoc]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right two _)
    have high := factors_bound nz left (skip_one ne 1 dv)
    change degree2 (onDisk 0 1 Q)+(degree2 (onDisk 1 1 Q)+2) ≤ _ at high
    omega

theorem loss_zero_or_two_le (P : ℤ[X]) (a d : ℕ) :
    let parent := degree2 (onDisk a d P)
    let children := degree2 (onDisk a (d+1) P) + degree2 (onDisk (a+2^d) (d+1) P)
    parent = children ∨ children+2 ≤ parent := by
  have h := no_single_step (onDisk a d P)
  simp only [nesting,mul_zero,add_zero,mul_one] at h
  have le := split P a d
  dsimp only
  omega

/-- A negative control. The no-single rule alone gives no parity law. -/
def control : ℤ[X] := X^3+X+1

theorem odd_control : degree2 control = 3 ∧ degree2 (onDisk 0 1 control) = 0 ∧
    degree2 (onDisk 1 1 control) = 0 := by
  have base : (control.map red).natDegree = 3 := by
    simp only [control,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_one,natDegree_add_one]
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have top : Layer control 0 3 := by
    refine ⟨control,by simp,?_,base⟩
    intro z
    rw [z,natDegree_zero] at base
    contradiction
  have zero : (2:F[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=F)) (by decide : (2:F)=0)
  have one : (1:F[X])+1=0 := by rw [one_add_one_eq_two,zero]
  have a : (onDisk 0 1 control).map red=1 := by
    simp [control,onDisk,red,zero]
  have b : (onDisk 1 1 control).map red=1 := by
    simp [control,onDisk,red,zero,one]
  have unit (f : ℤ[X]) (h : f.map red=1) : Layer f 0 0 :=
    ⟨f,by simp,by rw [h];exact one_ne_zero,by rw [h,natDegree_one]⟩
  exact ⟨top.degree,(unit _ a).degree,(unit _ b).degree⟩

end Stripes

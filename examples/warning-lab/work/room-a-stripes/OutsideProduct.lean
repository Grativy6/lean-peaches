import ClearQuadratic

noncomputable section
namespace Stripes.Lift
open Polynomial Finset

theorem scalar {n : ℕ} {x : ℤ} (h : OrderTwo n x) : Layer (C x) n 0 := by
  obtain ⟨u,rfl,unit⟩ := h.factors
  refine ⟨C u,C_mul,?_,?_⟩
  · rw [Polynomial.map_C,Ne,C_eq_zero,red_zero]
    exact unit
  · rw [Polynomial.map_C,natDegree_C]

theorem unscale {n m i : ℕ} {x : ℤ} {P : ℤ[X]}
    (h : OrderTwo n x) (v : Layer (C x * P) (n+m) i) : Layer P m i := by
  have ne : P ≠ 0 := by intro z;exact v.nonzero (by simp [z])
  obtain ⟨b,g⟩ := degree2_spec ne
  obtain ⟨u,t⟩ := ((scalar h).mul g).unique v
  simpa only [show b=m by omega,show degree2 P = i by omega] using g

theorem under_zero {h : ℕ} {P : ℤ[X]} (v : Layer P h 0) (a d : ℕ) :
    Layer (onDisk a d P) h 0 := by
  obtain ⟨f,eq,nz,deg⟩ := v
  have same : (onDisk a d f).map red = f.map red := by
    rw [onDisk,map_comp,eq_C_of_natDegree_eq_zero deg,C_comp]
  refine ⟨onDisk a d f,?_,by rw [same];exact nz,by rw [same];exact deg⟩
  rw [eq,disk_mul]
  simp [onDisk]

theorem under_dvd {h : ℕ} {P : ℤ[X]} (v : C ((2:ℤ)^h) ∣ P) (a d : ℕ) :
    C ((2:ℤ)^h) ∣ onDisk a d P := by
  obtain ⟨R,eq⟩ := v
  refine ⟨onDisk a d R,?_⟩
  simp [onDisk,eq]

variable {r d i t μ ε k : ℕ} {s : Finset ℕ}

theorem factor_bound (mem : i ∈ indices r) {v : ℕ} (h : OrderTwo v ((A r:ℤ)-i)) :
    2^v ≤ A r := by
  have dv := Int.natAbs_dvd_natAbs.mpr h.lower
  rw [Int.natAbs_pow] at dv
  have size : 2^v ≤ ((A r:ℤ)-i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h.ne_zero) dv
  have le := mem_range.mp (mem_erase.mp mem).2
  omega

theorem constant_product (small : A r < 2^d) (sub : s ⊆ indices r) :
    ∃ n, OrderTwo n (Q r s) ∧ Layer (productAt r d s) n 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : OrderTwo 0 1 := OrderTwo.unit (by decide)
    exact ⟨0,by simpa [Q] using h,by simpa [productAt] using scalar h⟩
  | @insert j s out ih =>
    obtain ⟨mem,rest⟩ := insert_subset_iff.mp sub
    obtain ⟨n,f,g⟩ := ih rest
    have diff := (mem_erase.mp mem).1
    obtain ⟨v,order⟩ := OrderTwo.exists_of_ne (show (A r:ℤ)-j ≠ 0 by omega)
    have le : v < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((factor_bound mem order).trans_lt small)
    have lin : Layer (factorAt r d j) v 0 := by
      apply (scalar order).add_high
      exact dvd_mul_of_dvd_left (_root_.map_dvd C (pow_dvd_pow (2:ℤ) le)) _
    refine ⟨v+n,?_,?_⟩
    · rw [Q,prod_insert out];exact order.mul f
    · rw [productAt,prod_insert out];exact lin.mul g

theorem Site.order_Q (site : Site r t d μ ε k) :
    OrderTwo (t+L r) (Q r (indices r)) := by
  rw [Q,base_product site.context.has,add_comm]
  exact (OrderTwo.pow _).mul site.context.order

theorem Site.product (site : Site r t d μ ε k) :
    Layer (productAt r d (indices r)) (t+L r) 0 := by
  obtain ⟨n,order,lay⟩ := constant_product site.within (Subset.refl (indices r))
  rw [← order.unique site.order_Q]
  exact lay

theorem Site.omission (site : Site r t d μ ε k) (mem : i ∈ indices r) :
    (2:ℤ)^t ∣ den r (indices r) i ∧
      C ((2:ℤ)^t) ∣ productAt r d ((indices r).erase i) := by
  have diff := (mem_erase.mp mem).1
  obtain ⟨v,order⟩ := OrderTwo.exists_of_ne (show (A r:ℤ)-i ≠ 0 by omega)
  have lt : A r < 2^(L r+1) := by rw [A,pow_succ];have := J_lt_high r;omega
  have le : v < L r+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((factor_bound mem order).trans_lt lt)
  obtain ⟨n,a,b⟩ := constant_product site.within (erase_subset i (indices r))
  have full := order.mul a
  change OrderTwo (v+n) (((A r:ℤ)-i) * den r (indices r) i) at full
  rw [exchange site.context.has mem] at full
  have eq := full.unique ((OrderTwo.pow _).mul site.context.order)
  have powers := pow_dvd_pow (2:ℤ) (by omega : t ≤ n)
  exact ⟨dvd_trans powers a.lower,dvd_trans (map_dvd C powers) b.divides⟩

theorem Site.error (site : Site r t d μ ε k) :
    C ((2:ℤ)^(3*(t+L r)+μ+2)) ∣ stepX d ^ 3 * rest r d k (indices r) := by
  have high : C ((2:ℤ)^(3*t)) ∣ rest r d k (indices r) := by
    apply dvd_sum
    intro i mem
    obtain ⟨p,q⟩ := site.omission mem
    rw [show 3*t=t+t+t by omega,pow_add,C_mul,pow_add,pow_two]
    exact mul_dvd_mul (_root_.map_dvd C (dvd_mul_of_dvd_right (mul_dvd_mul p p) _)) q
  have lead : C ((2:ℤ)^(3*d)) ∣ stepX d ^ 3 := by
    rw [mul_comm 3 d,pow_mul,C_pow,stepX,mul_pow]
    exact dvd_mul_right _ _
  apply dvd_trans _ (mul_dvd_mul lead high)
  rw [← C_mul,← pow_add]
  exact map_dvd C (pow_dvd_pow _ site.cubic)

end Stripes.Lift

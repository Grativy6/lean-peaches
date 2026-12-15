import BankBounds
import OneReading

/-! Checked bank and wave bounds at the two physical timestamps. -/
noncomputable section
namespace RingLab.Drift
open Real RingLab.Frame RingLab.Reference

private theorem near0 : 0.4492 ≤ exp (-0.8) := by
  have h := abs_le.mp (exp_bound (x:=-0.8) (by norm_num) (n:=8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem near1 : 0.56471 ≤ exp (-(4/7)) ∧ exp (-(4/7)) ≤ 0.56473 := by
  have h := abs_le.mp (exp_bound (x:=-(4/7)) (by norm_num) (n:=8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  constructor <;> linarith

theorem before : 0.01 < bank 1.25 0.25 := by
  have b := (bracket (by norm_num : (0:ℝ)≤0.25) (by norm_num)).2
  rw [plain,shape,show (-4:ℝ)/(1+0.25)=↑(4:ℕ)*(-0.8) by norm_num,exp_nat_mul] at b
  have h := mul_le_mul pi_gt_d4.le (pow_le_pow_left₀ (by norm_num) near0 4)
    (by norm_num) pi_pos.le
  norm_num at h b ⊢
  linarith only [b,h]

theorem later : 0.0161 ≤ bank 1.25 0.75 ∧ bank 1.25 0.75 ≤ 0.0163 := by
  have b := bracket (by norm_num : (0:ℝ)≤0.75) (by norm_num)
  rw [plain,shape,show (-4:ℝ)/(1+0.75)=↑(4:ℕ)*(-(4/7)) by norm_num,exp_nat_mul] at b
  have h := mul_le_mul pi_gt_d4.le (pow_le_pow_left₀ (by norm_num) near1.1 4)
    (by norm_num) pi_pos.le
  have k := mul_le_mul pi_lt_d4.le (pow_le_pow_left₀ (exp_pos _).le near1.2 4)
    (by positivity) (by norm_num)
  norm_num at b h k ⊢
  constructor <;> linarith only [b,h,k]

theorem kept : retain 1.25 0.75 0.25 ≤ 0.536 := by
  have h := abs_le.mp (exp_bound (x:=-0.625) (by norm_num) (n:=6) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [retain,show (-1.25:ℝ)*(0.75-0.25) = -0.625 by norm_num]
  linarith

def wave : ℝ := v 1 (width 2 0.5 0.75) 2 0

theorem magnitude : 0.052066 ≤ wave ∧ wave ≤ 0.052067 := by
  rw [wave,Windows.same_speed (by norm_num)]
  exact Windows.middle.1

theorem live : 0 < wave := by linarith [magnitude.1]

private theorem dial : 0.557 ≤ cos (4*0.095)-sin (4*0.095) := by
  have h := abs_le.mp (sin_bound (x:=4*0.095) (by norm_num))
  norm_num at h
  have s : |sin (4*0.095)| ≤ 0.371 := by rw [abs_le];norm_num;constructor <;> linarith
  have c := cos_nonneg_of_mem_Icc (show 4*0.095 ∈ Set.Icc (-(π/2)) (π/2) by
    constructor <;> linarith [pi_gt_d2])
  have k := pow_le_pow_left₀ (abs_nonneg _) s 2
  rw [sq_abs] at k
  have p : 0.928 ≤ cos (4*0.095) := by
    apply (sq_le_sq₀ (by norm_num) c).mp
    linarith only [k,sin_sq_add_cos_sq (4*0.095)]
  linarith only [p,abs_le.mp s]

theorem early_purchase : One wave wave Windows.prior 0.00075 0.009 0.01 1.25 0.75 := by
  let B := bank 1.25 0.75-retain 1.25 0.75 0.25*0.01
  have hb : 0.01074 ≤ B := by unfold B; linarith [later.1,kept]
  have pb : 0<B := by linarith
  refine Or.inr ⟨0.25,0.01,by norm_num,by norm_num,by norm_num,before.le,pb,?_⟩
  have r : √(0.01:ℝ) = 0.1 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  rw [r,show (0.009:ℝ)/0.1+0.01*|0.75-0.25|=0.095 by norm_num,
    min_eq_right (by unfold Windows.prior; linarith [pi_gt_d2])]
  apply (price live live.le (by norm_num) (by norm_num) pb).mpr
  rw [effective,min_eq_left (by linarith [pi_gt_d2]),margin,←mul_sub]
  have l := mul_le_mul magnitude.1 dial (by norm_num) live.le
  refine ⟨by linarith, ?_⟩
  exact lt_of_lt_of_le (by norm_num : 16*(0.00075:ℝ)^2<0.01074*(0.052066*0.557)^2)
    (mul_le_mul hb (pow_le_pow_left₀ (by norm_num) l 2) (by norm_num) pb.le)

#print axioms later
#print axioms early_purchase
end RingLab.Drift

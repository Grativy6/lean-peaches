import Support
import ChargeClock
import TwoBills
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Spend 1/32 of a physical energy unit at time 7/4 on one signed
tangential speed at radius 7/4. Quantitative part before the shape test. -/
noncomputable section
namespace RingLab.Outside
open Real RingLab.Mixture RingLab.ChargeClock

def probe (F : Flow) := (7/4:ℝ)*F (7/4) ((7/4)^2)
def err : ℝ := 0.00075/√(1/32)

theorem physical {ι : Type} [Fintype ι] (c a : ι → ℝ) :
    probe (g c a (1/2)) = V c a (1/2) (7/4) (7/4) 0 := by simp [probe,V]

theorem battery : (1:ℝ)/32 < earned 1 2 (1/2) 2 (7/4) := by
  have e : 0.48 < exp (-(8/11)) := by
    have h := abs_le.mp (exp_bound (x:=-(8/11)) (by norm_num) (n:=6) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have small : exp (-4) < 0.019 := by
    have a : 2.71 < exp 1 := by linarith [exp_one_gt_d9]
    rw [exp_neg,inv_lt_comm₀ (exp_pos _) (by norm_num),
        show (4:ℝ)=↑(4:ℕ)*1 by norm_num,exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) a.le 4)
  have large : 0.2304 < exp (-(16/11)) := by
    rw [show -(16/11:ℝ) = -(8/11)+ -(8/11) by norm_num,exp_add,←sq]
    exact lt_of_eq_of_lt (by norm_num : (0.2304:ℝ)=0.48^2)
      ((sq_lt_sq₀ (by norm_num) (exp_pos _).le).mpr e)
  rw [work_to_date _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    show z 2 2 = 4 by norm_num [z],
    show z (width 2 (1/2) (7/4)) 2 = 16/11 by norm_num [z,width],scale,four,four]
  linarith only [mul_lt_mul_of_pos_left small pi_pos,mul_lt_mul_of_pos_left large pi_pos,pi_gt_d2]

set_option maxHeartbeats 600000 in
theorem reference : 0.03315 < probe classic ∧ probe classic < 0.033151 := by
  have h := abs_le.mp (exp_bound (x:=-(49/88)) (by norm_num) (n:=8) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [probe,classic,ω]
  norm_num [width]
  constructor <;> linarith

theorem error_bound : err < 0.004243 := by
  rw [err,div_lt_iff₀ (by positivity),←sq_lt_sq₀ (by norm_num) (by positivity),
    mul_pow,sq_sqrt (by norm_num)]
  norm_num

theorem accepts_reference {y : ℝ} (report : |y-probe classic| ≤ err) : 0.0289 < y := by
  linarith [error_bound,reference.1,(abs_le.mp report).1]

theorem normalized {F : Flow} {y : ℝ} (report : |y-probe F| ≤ err)
    (threshold : 0.0289 ≤ y) : 0.7437 < probe F / probe classic := by
  have p : 0 < probe classic := by linarith [reference.1]
  rw [lt_div_iff₀ p]
  linarith [reference.2,error_bound,(abs_le.mp report).2]

theorem shared_report {F : Flow} {y : ℝ}
    (ref : |y-probe classic| ≤ err) (other : |y-probe F| ≤ err) :
    0.7437 < probe F / probe classic := normalized other (accepts_reference ref).le

open scoped RealInnerProductSpace

/-- Apply a tested derivative or speed-comparison row Q. A caller supplies
the moment identities and numerical support check for its particular Q. -/
theorem gate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Flow} {y : ℝ} {L Q X : E}
    (bill : energyAt F 1 ≤ 1.01*(π/128))
    (read : |y-probe F| ≤ err) (high : 0.0289 ≤ y)
    (rep : ⟪L,X⟫ = probe F / probe classic)
    (mass : ‖X‖^2 = energyAt F 1 / (π/128))
    (price : ‖L‖^2 ≤ 1.0174)
    (pos : 0 < ⟪L,Q⟫) (gap : 0.47*‖Q‖^2 < ⟪L,Q⟫^2) :
    0 < ⟪Q,X⟫ := by
  apply mandatory pos gap _ price
  · rw [rep]
    exact (normalized read high).le
  · rw [mass,div_le_iff₀ (by positivity)]
    exact bill

#print axioms gate
#print axioms physical
#print axioms battery
#print axioms reference
#print axioms error_bound
#print axioms shared_report
end RingLab.Outside

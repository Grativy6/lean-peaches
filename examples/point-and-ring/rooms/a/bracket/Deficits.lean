import Packing
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Use the actual peak deficits of the chapter's vortex, divided by
the reference speed at radius two. B is the outer trace and C the inner. -/
noncomputable section
namespace RingLab.Probe.Band
open Real

def tightGap := 1 - outer/topSpeed
def wideGap := 1 - inner/topSpeed

theorem formulas :
    tightGap=1-3/2*exp (-(5/8)) ∧ wideGap=1-exp (3/8)/2 := by
  unfold wideGap tightGap topSpeed inner outer ω
  rw [board_speed]
  constructor
  · have e : exp (-((9:ℝ)/8))=exp (-(1/2))*exp (-(5/8)) := by rw [←exp_add];norm_num
    norm_num
    rw [e];field_simp;ring
  have e : exp (-((1:ℝ)/8))=exp (-(1/2))*exp (3/8) := by rw [←exp_add];norm_num
  norm_num
  rw [e];field_simp;ring

theorem certified_gaps :
    0.197107857<tightGap ∧ tightGap<ceilingB ∧
    0.272504292<wideGap ∧ wideGap<ceilingC := by
  have a : 0.5352614281 < exp (-(5/8)) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 0.5352614281)
      (exp_pos _).le (by decide : (8:ℕ)≠0)).mp
    rw [←exp_nat_mul,show ↑(8:ℕ)*(-(5/8:ℝ))= -((5:ℕ)*(1:ℝ)) by norm_num,exp_neg,exp_nat_mul]
    rw [lt_inv_comm₀ (by positivity) (by positivity)]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide : (5:ℕ)≠0)).trans (by norm_num)
  have b : exp (-(5/8)) < 0.5352614286 := by
    apply (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num : (0:ℝ) ≤ 0.5352614286)
      (by decide : (8:ℕ)≠0)).mp
    rw [←exp_nat_mul,show ↑(8:ℕ)*(-(5/8:ℝ))= -((5:ℕ)*(1:ℝ)) by norm_num,exp_neg,exp_nat_mul]
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (5:ℕ)≠0))
  have c : 1.4549914142 < exp (3/8) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1.4549914142)
      (exp_pos _).le (by decide : (8:ℕ)≠0)).mp
    rw [←exp_nat_mul,show ↑(8:ℕ)*(3/8:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (3:ℕ)≠0))
  have d : exp (3/8) < 1.454991415 := by
    apply (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1.454991415)
      (by decide : (8:ℕ)≠0)).mp
    rw [←exp_nat_mul,show ↑(8:ℕ)*(3/8:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide : (3:ℕ)≠0)).trans (by norm_num)
  rw [formulas.1,formulas.2,ceilingB,ceilingC]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

#print axioms formulas
#print axioms certified_gaps
end RingLab.Probe.Band

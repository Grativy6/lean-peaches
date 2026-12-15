import Fifth
import Mathlib.Tactic.LinearCombination

/-! Complete geometry of the possible deviations at 3, 7 and 11 o'clock.
The eleven o'clock argument is -pi/6, one turn below 11*pi/6. -/
noncomputable section
namespace RingLab.NineMarks
open Real

theorem seven (a b : ℝ) :
    residual a b (7*π/6)=2*√3*a-2*b := by
  rw [residual,show 3*(7*π/6)=π/2+π+2*π by ring,
    show 2*(7*π/6)=π/3+2*π by ring,show 7*π/6=π/6+π by ring,
    sin_add_two_pi,sin_add_two_pi,cos_add_two_pi,sin_add_pi,
    cos_add_pi,sin_add_pi,sin_pi_div_two,sin_pi_div_three,
    cos_pi_div_three,sin_pi_div_six,cos_pi_div_six]
  ring

theorem eleven (a b : ℝ) :
    residual a b (-(π/6))= -(2*√3*a)-2*b := by
  rw [residual,mul_neg,mul_neg,show 3*(π/6)=π/2 by ring,show 2*(π/6)=π/3 by ring,
    sin_neg,sin_neg,sin_neg,cos_neg,cos_neg,sin_pi_div_two,sin_pi_div_three,
    cos_pi_div_three,sin_pi_div_six,cos_pi_div_six]
  ring

def triple (a b : ℝ) := (residual a b (π/2),residual a b (7*π/6),residual a b (-(π/6)))

theorem total (a b : ℝ) :
    let (x,y,z) := triple a b
    x+y+z=0 ∧ x^2+y^2+z^2=24*(a^2+b^2) := by
  simp only [triple,hidden_at_three,seven,eleven]
  constructor
  · ring
  · linear_combination 8*a^2 * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem complete (x y z A : ℝ) :
    (∃ a b, a^2+b^2≤A^2 ∧ triple a b=(x,y,z)) ↔
    x+y+z=0 ∧ x^2+y^2+z^2≤24*A^2 := by
  constructor
  · rintro ⟨a,b,lim,hit⟩
    have e := total a b
    rw [hit] at e
    exact ⟨e.1,e.2.trans_le (by linarith)⟩
  · rintro ⟨sum,lim⟩
    let a := (y-z)*√3/12
    let b := x/4
    have scale : 2*√3*a=(y-z)/2 := by
      unfold a
      linear_combination (y-z)/6 * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hit : triple a b=(x,y,z) := by
      rw [triple,hidden_at_three,seven,eleven,scale,Prod.mk.injEq,Prod.mk.injEq]
      unfold b
      exact ⟨by ring,by linarith,by linarith⟩
    have e := total a b
    rw [hit] at e
    exact ⟨a,b,by linarith [e.2],hit⟩

#print axioms total
#print axioms complete
end RingLab.NineMarks

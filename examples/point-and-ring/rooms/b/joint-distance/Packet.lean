import Rival

/-! A test almost orthogonal to every allowed comparison excludes
an alleged match. The quantitative inputs are in the interval check. -/
noncomputable section
namespace RingLab.Joint
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem visible {q p h : E} (proj : ‖p‖ ≤ 183)
    (small : |⟪p,h⟫| ≤ 0.00000002 * ‖p‖)
    (mass : ‖h‖ ≤ 0.084) (value : 0.0034 < |⟪q,h⟫|) :
    0.035 < ‖q-p‖ := by
  by_contra! bad
  have m := (abs_real_inner_le_norm (q-p) h).trans
    (mul_le_mul bad mass (norm_nonneg h) (by norm_num))
  rw [inner_sub_left] at m
  have a := abs_add_le (⟪q,h⟫ - ⟪p,h⟫) ⟪p,h⟫
  rw [sub_add_cancel] at a
  linarith only [a,value,small,proj,m]

/-- p is the orthogonal projection of q onto a span containing the
unit direction and the candidate. A single sign is tested here. -/
theorem excluded {b Y q p h : E} (unit : ‖b‖^2 = 1)
    (cap : ‖Y‖^2 ≤ 1.00001) (turn : 0.99999 ≤ ⟪b,Y⟫)
    (cost : ‖q‖^2 ≤ 183^2)
    (clear : (1.00001 - 0.99999^2)*(‖q‖^2-0.035^2) <
      1.00001*⟪b,q⟫^2)
    (sign : 0 < ⟪b,q⟫)
    (py : ⟪p,Y⟫ = ⟪q,Y⟫) (pb : ⟪b,p⟫ = ⟪b,q⟫)
    (orth : ‖p‖^2 + ‖q-p‖^2 = ‖q‖^2)
    (small : |⟪p,h⟫| ≤ 0.00000002 * ‖p‖)
    (mass : ‖h‖ ≤ 0.084) (value : 0.0034 < |⟪q,h⟫|) : 0 < ⟪q,Y⟫ := by
  have bound : ‖p‖ ≤ 183 := by nlinarith only [cost,orth,sq_nonneg ‖q-p‖]
  have big := visible bound small mass value
  have d : 0.035^2 < ‖q-p‖^2 := by nlinarith
  rw [← py]
  refine Remote.active unit (by norm_num) (by norm_num) cap turn (by rwa [pb]) ?_
  rw [pb]
  linarith only [clear,d,orth]

theorem budget {A B x y : ℝ} (a : A^2 ≤ 0.17) (b : B^2 ≤ 1531)
    (price : x^2+y^2 ≤ 21.747*0.000030) :
    A*x+B*y+0.00000001 < 0.9996 := by
  have h := mul_le_mul (add_le_add a b) price
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  by_contra! bad
  have g : 0.999599 ≤ A*x+B*y := by linarith
  have t := pow_le_pow_left₀ (by norm_num) g 2
  nlinarith only [sq_nonneg (A*y-B*x),h,t]

#print axioms visible
#print axioms excluded
#print axioms budget
end RingLab.Joint

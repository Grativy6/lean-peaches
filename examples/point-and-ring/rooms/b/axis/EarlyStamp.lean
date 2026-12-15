import PurePair

/-! A meter that returns the scheduled numerical pair but actually samples
the spin a little earlier. The x parameter describes a pure Gaussian. -/
noncomputable section
namespace RingLab.Axis
open Real RingLab.Mixture

theorem same_numbers {x : ℝ} (h : 2 < 4*x^2) :
    spin (3 - 2*(x-1)^2) (one h) = spin 3 original := by
  have ne : x ≠ 0 := by rintro rfl;norm_num at h
  rw [axial,axial]
  change ω _ _ 0 = ω _ _ 0
  rw [show width (4*x^2-2) (1/2) (3-2*(x-1)^2) = 8*x by unfold width;ring,
      show width 2 (1/2) 3=8 by norm_num [width]]
  simp only [ω,neg_zero,zero_div,exp_zero,mul_one]
  field_simp

theorem one_eighth_early :
    (∃ F : World, total 1 F = total 1 original ∧ spin (23/8) F = spin 3 original ∧
      ∀ q : ℝ, q ≠ 25/8 → Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) (25/8)) ∧
    (∃ G : World, total 1 G = total 1 original ∧ spin (23/8) G = spin 3 original ∧
      ∀ q : ℝ, q ≠ 41/8 → Mixture.speed (G.val 3) q < Mixture.speed (G.val 3) (41/8)) := by
  have a : (2:ℝ) < 4*(3/4)^2 := by norm_num
  have b : (2:ℝ) < 4*(5/4)^2 := by norm_num
  constructor
  · refine ⟨one a,single_bill a,?_,?_⟩
    · convert same_numbers a using 2; norm_num
    · rw [show (25:ℝ)/8=location (3/4) by norm_num [location]]
      exact fun _ h => single_crest a h
  · refine ⟨one b,single_bill b,?_,?_⟩
    · convert same_numbers b using 2; norm_num
    · rw [show (41:ℝ)/8=location (5/4) by norm_num [location]]
      exact fun _ h => single_crest b h

#print axioms same_numbers
#print axioms one_eighth_early
end RingLab.Axis

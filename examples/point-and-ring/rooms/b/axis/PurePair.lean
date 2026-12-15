import OffClock

/-! At energy time one, even a single positive Gaussian can fool a
mistimed check near three. The exact-timing deficit is quadratic. -/
noncomputable section
namespace RingLab.Axis
open Real RingLab.Mixture

variable {x : ℝ}

def one (h : 2 < 4*x^2) : World :=
  ⟨fun t => ω (x^2) (width (4*x^2-2) (1/2) t), by
    refine ⟨Unit,inferInstance,fun _ => x^2,fun _ => 4*x^2-2,fun _ => by linarith,?_⟩
    funext t q
    simp [g]⟩

theorem single_bill (h : 2 < 4*x^2) : total 1 (one h) = total 1 original := by
  have a : 0 < 4*x^2 := by linarith
  have hp : x ≠ 0 := by rintro rfl;norm_num at h
  change pairing (ω (x^2) (width (4*x^2-2) (1/2) 1)) (ω (x^2) (width (4*x^2-2) (1/2) 1))
    = earlier original
  rw [exact_reading.1,show width (4*x^2-2) (1/2) 1 = 4*x^2 by unfold width;ring,
    (cross _ _ a a).2]
  field_simp
  ring

theorem single_spin (hx : 0 < x) (h : 2 < 4*x^2) :
    spin (1+2*x) (one h) = spin (1+2*x) original := by
  rw [axial,axial]
  change ω _ _ 0 = ω _ _ 0
  rw [show width (4*x^2-2) (1/2) (1+2*x) = x * width 2 (1/2) (1+2*x) by
    unfold width;ring]
  simp only [ω,neg_zero,zero_div,exp_zero,mul_one,mul_pow]
  field_simp

def location (x : ℝ) := 2*(x^2+1)

theorem single_crest (h : 2 < 4*x^2) {q : ℝ} (ne : q ≠ location x) :
    Mixture.speed ((one h).val 3) q < Mixture.speed ((one h).val 3) (location x) := by
  have a : 0 < width (4*x^2-2) (1/2) 3 :=
    positive (by linarith) (by norm_num) (by norm_num)
  have b : x^2 ≠ 0 := by linarith
  have e : location x = width (4*x^2-2) (1/2) 3 / 2 := by unfold location width; ring
  change speedSq (x^2) _ q < speedSq (x^2) _ (location x)
  rw [e] at ne ⊢
  exact unique a b ne

theorem deficit (h : 2 < 4*x^2) :
    1-64*spin 3 (one h) = (1 - 4/location x)^2 := by
  rw [axial]
  change 1 - 64*ω (x^2) (width (4*x^2-2) (1/2) 3) 0 = _
  rw [show width (4*x^2-2) (1/2) 3 = 4*(x^2+1) by unfold width; ring]
  simp only [ω,neg_zero,zero_div,exp_zero,mul_one,location]
  field_simp
  ring

theorem paper_examples :
    (∃ F : World, total 1 F = total 1 original ∧ spin (5/2) F = spin (5/2) original ∧
      ∀ q : ℝ, q ≠ 25/8 → Mixture.speed (F.val 3) q < Mixture.speed (F.val 3) (25/8)) ∧
    (∃ G : World, total 1 G = total 1 original ∧ spin (7/2) G = spin (7/2) original ∧
      ∀ q : ℝ, q ≠ 41/8 → Mixture.speed (G.val 3) q < Mixture.speed (G.val 3) (41/8)) := by
  have a : (2:ℝ) < 4*(3/4)^2 := by norm_num
  have b : (2:ℝ) < 4*(5/4)^2 := by norm_num
  constructor
  · refine ⟨one a,single_bill a,?_,?_⟩
    · convert single_spin (by norm_num) a using 2 <;> norm_num
    · rw [show (25:ℝ)/8=location (3/4) by norm_num [location]]
      exact fun _ h => single_crest a h
  · refine ⟨one b,single_bill b,?_,?_⟩
    · convert single_spin (by norm_num) b using 2 <;> norm_num
    · rw [show (41:ℝ)/8=location (5/4) by norm_num [location]]
      exact fun _ h => single_crest b h

#print axioms deficit
#print axioms paper_examples
end RingLab.Axis

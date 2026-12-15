import Diameter

/-! One common dial correction, the old six sensors, and two new sensors.
The bound on the remaining angular error is one degree. -/
noncomputable section
namespace RingLab.Opposite
open Real RingLab.Frame

/-- Either of the two observations on a diameter can err in either direction. -/
def pairOK (y f : ℝ → ℝ) (t j : ℝ) :=
  |y t - f t| ≤ 1/√j ∧ |y (t+π) - f (t+π)| ≤ 1/√j

def Good (y f : ℝ → ℝ) :=
  pairOK y f (π/12) 41.11 ∧ pairOK y f 0 38.64 ∧
  pairOK y f (π/3) 19.77 ∧ pairOK y f (-(π/3)) 16.06

theorem cost :
    (32.83:ℝ) + 2*(41.11+38.64+19.77+16.06) = 263.99 ∧
    (0.1:ℝ)/√32.83 ≤ π/180 := by
  refine ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by norm_num)]
  have h := pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2
  linarith only [h]

private theorem lower : 0.43836 < sin (13*π/90) := by
  let z := 13*π/270
  have lo : 0.1512618 < z := by unfold z; linarith [pi_gt_d6]
  have hi : z < 0.151262 := by unfold z; linarith [pi_lt_d6]
  have pos : 0 < z := by linarith
  have a := abs_le.mp (sin_bound (x:=z) (by rw [abs_of_pos pos]; linarith))
  rw [abs_of_pos pos] at a
  have b := pow_le_pow_left₀ pos.le hi.le 3
  have c := pow_le_pow_left₀ (by norm_num) lo.le 3
  have e := pow_le_pow_left₀ pos.le hi.le 5
  have sl : 0.150684 < sin z := by linarith
  have sh : sin z < 0.150687 := by linarith
  rw [show 13*π/90=3*z by unfold z;ring,sin_three_mul]
  linarith only [sl,pow_le_pow_left₀ (by linarith : 0 ≤ sin z) sh.le 3]

private theorem margin_good :
    0.43836 < sin (3*(π/12)) * margin 1 1 (π/180+π/48) := by
  rw [margin,show 3*(π/12)=π/4 by ring]
  have l := lower
  rw [show 13*π/90 = π/4 - 4*(π/180+π/48) by ring,sin_sub,
    cos_pi_div_four,sin_pi_div_four] at l
  rw [sin_pi_div_four]
  linarith

theorem signal_gap (x : Profile) {g : ℝ → ℝ} (odd : ∀ t, g (t+π) = -g t)
    {δ : ℝ} (err : |δ| ≤ 0.1/√32.83) (hu : |x.u| ≤ 1) :
    (1 ≤ x.v → 0.43836 < contrast (avg (signal x g δ)) (π/12)) ∧
    (x.v ≤ -1 → contrast (avg (signal x g δ)) (π/12) < -0.43836) := by
  have bound : |δ+π/48| ≤ π/180+π/48 := by
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (show 0 < π/48 by positivity)]
    exact add_le_add (err.trans cost.2) le_rfl
  have h := guaranteed (x:=x) (V:=1) one_pos (by linarith [pi_pos]) bound hu
  have k : 0 < sin (3*(π/12)) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  rw [diameter x odd,show π/12/4=π/48 by ring]
  constructor
  · exact fun hv => margin_good.trans_le (mul_le_mul_of_nonneg_left (h.1 hv) k.le)
  · intro hv
    linarith only [margin_good,mul_le_mul_of_nonneg_left (h.2 hv) k.le]

private theorem mean_error {y f : ℝ → ℝ} {t j e : ℝ} (ok : pairOK y f t j)
    (hj : 0<j) (he : 0<e) (bound : 1 ≤ e^2*j) : |avg y t - avg f t| ≤ e := by
  have h : 1/√j ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rwa [mul_pow, sq_sqrt hj.le,one_pow]
  rw [avg,avg,abs_le]
  constructor <;> linarith [abs_le.mp (ok.1.trans h), abs_le.mp (ok.2.trans h)]

private theorem weights :
    weight (π/12) = (1+√3)/3 ∧ weight (π/12-π/3) = 1/3 ∧
    weight (π/12+π/3) = (1-√3)/3 := by
  unfold weight
  rw [show 2*(π/12)=π/6 by ring,show 2*(π/12-π/3)=-(π/2) by ring,
    show 2*(π/12+π/3)=π-π/6 by ring,cos_neg,cos_pi_div_two,cos_pi_sub,cos_pi_div_six]
  exact ⟨by ring,by ring,by ring⟩

theorem reading_error {y f : ℝ → ℝ} (ok : Good y f) :
    |contrast (avg y) (π/12) - contrast (avg f) (π/12)| < 0.43835 := by
  obtain ⟨e,n,p,q⟩ := ok
  have e1 := mean_error (e:=0.15597) e (by norm_num) (by norm_num) (by norm_num)
  have n1 := mean_error (e:=0.16088) n (by norm_num) (by norm_num) (by norm_num)
  have p1 := mean_error (e:=0.22491) p (by norm_num) (by norm_num) (by norm_num)
  have q1 := mean_error (e:=0.24954) q (by norm_num) (by norm_num) (by norm_num)
  have s1 : 1 < √(3:ℝ) := by rw [Real.lt_sqrt zero_le_one];norm_num
  have s2 : √(3:ℝ) < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)];norm_num
  have aa := mul_le_mul_of_nonneg_left n1 (show 0 ≤ (1+√3)/3 by positivity)
  have bb := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (√3-1)/3 by linarith)
  rw [←abs_of_nonneg (show 0 ≤ (1+√3)/3 by positivity),←abs_mul] at aa
  rw [←abs_of_nonneg (show 0 ≤ (√3-1)/3 by linarith),←abs_mul] at bb
  rw [abs_of_nonneg (show 0 ≤ (1+√3)/3 by positivity)] at aa
  rw [abs_of_nonneg (show 0 ≤ (√3-1)/3 by linarith)] at bb
  unfold contrast
  rw [weights.1,weights.2.1,weights.2.2,abs_lt]
  constructor <;> linarith only [abs_le.mp aa, abs_le.mp bb, abs_le.mp e1, abs_le.mp p1, s2]

theorem sign_test (x : Profile) {g y : ℝ → ℝ} (odd : ∀ t, g (t+π) = -g t)
    {δ : ℝ} (err : |δ| ≤ 0.1/√32.83) (hu : |x.u| ≤ 1) (ok : Good y (signal x g δ)) :
    (1 ≤ x.v → 0 < contrast (avg y) (π/12)) ∧
    (x.v ≤ -1 → contrast (avg y) (π/12) < 0) := by
  have h := signal_gap x odd err hu
  have k := abs_lt.mp (reading_error ok)
  exact ⟨fun a => by linarith [h.1 a], fun a => by linarith [h.2 a]⟩

#print axioms cost
#print axioms sign_test
end RingLab.Opposite

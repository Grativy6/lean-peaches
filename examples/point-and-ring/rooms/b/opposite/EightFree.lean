import Diameter
import Coverage

/-! The same eight positions and budget, applied to the two independent
classes of profiles. The sign experiment allows every odd disturbance. -/
noncomputable section
namespace RingLab.Opposite
open Real RingLab.Frame RingLab.AngularPower

def angle (i : Fin 8) : ℝ := 2*π*((i.val+1/2:ℝ)/8)
def front (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩
def back (i : Fin 4) : Fin 8 := ⟨i.val+4, by omega⟩

def means (y : Fin 8 → ℝ) (i : Fin 4) := (y (front i) + y (back i))/2
def eps : ℝ := 1 / √7.112

theorem positions (i : Fin 8) :
    ((angle i / (2*π) : ℝ) : Probe.Circle) = Probe.grid i := by
  unfold angle Probe.grid
  rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
  norm_num

private theorem small : eps < 0.375 := by
  unfold eps
  rw [div_lt_iff₀ (by positivity),← sq_lt_sq₀ zero_le_one (by positivity),
      mul_pow,sq_sqrt (by norm_num)]
  norm_num

theorem stop (turn : Probe.Circle) :
    Probe.Reliable 1 4 (fun i : Fin 8 => Probe.grid i + turn) (fun _ => eps) := by
  rw [Probe.reliable_iff (by norm_num) (fun _ => by unfold eps; positivity)]
  intro z
  obtain ⟨i,hi⟩ := Probe.mesh (N:=8) (by decide) (z-turn)
  refine ⟨i,?_⟩
  rw [←dist_add_right (Probe.grid i) (z-turn) turn,sub_add_cancel] at hi
  norm_num at hi
  linarith [small]

private theorem periodic (x : Profile) (t : ℝ) : speed x (t+π) = speed x t := by
  unfold speed
  rw [show 2*(t+π)=2*t+2*π by ring,cos_add_two_pi,sin_add_two_pi,
    show 4*(t+π)=4*t+2*π+2*π by ring,cos_add_two_pi,cos_add_two_pi,
    sin_add_two_pi,sin_add_two_pi]

private theorem record (x : Profile) (i : Fin 4) :
    atFour (asSignal x) i = speed x (angle (front i)) := by
  fin_cases i <;> simp [atFour,read_signal,angle,front]
  · congr 1; ring
  · congr 1; ring
  · rw [← periodic x (-(3*π/8))]
    congr 1; ring
  · rw [← periodic x (-(π/8))]
    congr 1; ring

private theorem through_mean (x : Profile) {g : ℝ → ℝ} (odd : ∀ t, g (t+π) = -g t)
    (δ : ℝ) (y : Fin 8 → ℝ)
    (ok : ∀ i, |y i - signal x g δ (angle i)| ≤ eps) :
    Allowed eps (asSignal (rotate x δ)) (means y) := by
  intro i
  have same : angle (back i) = angle (front i) + π := by
    simp [back,front,angle];ring
  have a := ok (front i)
  have b := ok (back i)
  rw [same] at b
  rw [record,←cancel x odd,avg,means,abs_le]
  constructor <;> linarith [abs_le.mp a,abs_le.mp b]

private theorem dial_ok : (0.1:ℝ)/√3.123 ≤ 0.05659 := by
  rw [div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by norm_num)]
  norm_num

private theorem usable : 0.75 < margin 1 1 0.05659 := by
  have s : |sin (4*0.05659)| ≤ 0.22444 := by
    have h := abs_le.mp (sin_bound (x:=4*0.05659) (by norm_num))
    norm_num at h
    rw [abs_le]
    constructor <;> linarith
  have c := cos_nonneg_of_mem_Icc (show 4*0.05659 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_gt_d2],by linarith [pi_gt_d2]⟩)
  have k := pow_le_pow_left₀ (abs_nonneg _) s 2
  rw [sq_abs] at k
  have l : 0.97448 ≤ cos (4*0.05659) := by
    apply (sq_le_sq₀ (by norm_num) c).mp
    linarith [sin_sq_add_cos_sq (4*0.05659)]
  unfold margin
  linarith [abs_le.mp s]

theorem sign (x : Profile) {g : ℝ → ℝ} (odd : ∀ t, g (t+π) = -g t)
    {δ : ℝ} (err : |δ| ≤ 0.1/√3.123) (hu : |x.u| ≤ 1)
    (y : Fin 8 → ℝ) (ok : ∀ i, |y i - signal x g δ (angle i)| ≤ eps) :
    (1 ≤ x.v → 0 < readV (means y)) ∧ (x.v ≤ -1 → readV (means y) < 0) := by
  have h := guaranteed (x:=x) (V:=1) one_pos (by linarith [pi_gt_d2]) (err.trans dial_ok) hu
  have k := deviation (through_mean x odd δ y ok)
  change |readV (means y) - (rotate x δ).v| ≤ 2*eps at k
  exact ⟨fun a => by linarith [h.1 a,abs_le.mp k,usable,small],
    fun a => by linarith [h.2 a,abs_le.mp k,usable,small]⟩

theorem total : (3.123:ℝ) + (∑ _ : Fin 8, (7.112:ℝ)) = 60.019 := by norm_num

#print axioms positions
#print axioms stop
#print axioms sign
#print axioms total
end RingLab.Opposite

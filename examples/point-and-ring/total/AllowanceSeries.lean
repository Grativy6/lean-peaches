import CayleyBand

/-! A single rate for different instruments. In this chapter the
weighted error b = p+2d is in ppm. It may run from 0 to 400. -/
noncomputable section
namespace RingLab.PressureMoments
open Real Finset RingLab.Mixture RingLab.Gauge RingLab.Band
variable {ι : Type} [Fintype ι] (c a : ι → ℝ) {b d : ℝ}

def load (b d : ℝ) := (4500 + 150*b + d)/1000000

theorem wide_term {m : ℕ → ℝ} (limit : b ≤ 400)
    (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ b/1000000)
    {x : ℝ} (hx : 0≤x) (k : ℕ) : |term m x k| ≤ 0.04 * mass x k := by
  have small (j : ℕ) : |m j| ≤ 0.02 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have r := cost (j+1)
    rw [sum_range_succ] at r
    have h : 0 ≤ ∑ i ∈ range j, m i^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have p : 0 ≤ mass x k := by unfold mass;positivity
  rw [term,abs_mul,abs_of_nonneg p,mul_comm (0.04:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (by linarith only [small k,small (k+1)])) p

theorem wide_series {m : ℕ → ℝ} {y : ℝ}
    (limit : b ≤ 400) (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ b/1000000)
    (turn : m 0 ≤ d/1000000) (total : HasSum (term m (1/2)) y) :
    y < load b d := by
  have tr := hasSum_le (fun j => (abs_le.mp (wide_term limit cost
    (by norm_num : (0:ℝ)≤1/2) (j+5))).2)
    (tail total 5) ((tail (series _) 5).mul_left 0.04)
  have field := cost 6
  norm_num [term,mass,sum_range_succ,Nat.factorial] at tr field
  unfold load
  linarith only [field,turn,tr,exp_small,sq_nonneg (m 0),young (3/2) (m 1),
    young (5/8) (m 2),young (7/48) (m 3),young (3/128) (m 4),young (1/384) (m 5)]

theorem wide_crest (ha : ∀ i, 0<a i) (limit : b ≤ 400)
    (cost : 256*well (g c a (1/2)) 1 ≤ b/1000000)
    (paid : 16*turn (g c a (1/2)) 1 3 ≤ d/1000000) :
    amp (g c a (1/2)) 4 < load b d * Band.crest := by
  have h := recover c a ha 4
  rw [show (4:ℝ)/8 = 1/2 by norm_num] at h
  rw [←first c a ha] at paid
  have upper := wide_series limit (fun k => (budget c a ha k).trans cost) paid h
  rw [amp,show √(4:ℝ)=2 by norm_num,ref_value]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 < 64*exp (1/2)).le
  field_simp
  linarith

theorem local_speed (ha : ∀ i, 0<a i) (limit : b ≤ 400)
    (cost : 256*well (g c a (1/2)) 1 ≤ b/1000000)
    {q r : ℝ} (hq : 0≤q) (hr : 0≤r) (within : q≤r^2) :
    |amp (g c a (1/2)) q| ≤ r * 0.033 * Band.crest := by
  have en := recover c a ha q
  have sum (j : ℕ) := (budget c a ha j).trans cost
  have hi := hasSum_le (fun j => (abs_le.mp (wide_term limit sum
    (by positivity : 0≤q/8) j)).2) en ((series _).mul_left 0.04)
  have lo := hasSum_le (fun j => (abs_le.mp (wide_term limit sum
    (by positivity : 0≤q/8) j)).1) ((series _).mul_left 0.04).neg en
  have a0 : |g c a (1/2) 3 q| ≤ 0.04 / 64 := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ (exp_pos (q/8));linarith
    · apply le_of_mul_le_mul_left _ (exp_pos (q/8));linarith
  rw [amp,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc r]
  apply mul_le_mul (Real.sqrt_le_iff.mpr ⟨hr,within⟩) _ (abs_nonneg _) hr
  apply a0.trans
  rw [ref_value]
  field_simp
  linarith only [exp_small]

end RingLab.PressureMoments

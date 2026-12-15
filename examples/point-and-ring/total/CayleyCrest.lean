import CayleySeries

/-! Projection onto the measured turn at the nominal peak. The first four
terms are charged to the sum of squares. The remainder is an exponential
series at one half, with no numerical integration. -/
noncomputable section
namespace RingLab.PressureMoments
open Real Finset RingLab.Mixture RingLab.Gauge RingLab.Band
variable {ι : Type} [Fintype ι] (c a : ι → ℝ)

theorem tail {f : ℕ → ℝ} {x : ℝ} (h : HasSum f x) (k : ℕ) :
    HasSum (fun n => f (n+k)) (x - ∑ i ∈ range k, f i) := by
  rw [hasSum_nat_add_iff,sub_add_cancel]; exact h

theorem exp_small : exp (1/2) < 1.65 := by
  rw [exp_half]
  exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [exp_one_lt_d9])

theorem young (r x : ℝ) : r*x ≤ 150*x^2 + r^2/600 := by
  linarith only [sq_nonneg (300*x-r)]

theorem crest_series {m : ℕ → ℝ} {y : ℝ}
    (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ 0.000030)
    (turn : m 0 ≤ 0.000015) (total : HasSum (term m (1/2)) y) :
    y < 0.009 := by
  have tr := hasSum_le (fun j => (abs_le.mp (per_term cost
    (by norm_num : (0:ℝ)≤1/2) (j+4))).2)
    (tail total 4) ((tail (series _) 4).mul_left 0.011)
  have field := cost 5
  norm_num [term,mass,sum_range_succ,Nat.factorial] at tr field
  linarith only [field,turn,tr,exp_small,sq_nonneg (m 0),
    young (3/2) (m 1),young (5/8) (m 2),young (7/48) (m 3),young (1/48) (m 4)]

theorem ref_value :
    Band.crest = (2:ℝ)/(64*exp (1/2)) := by
  have eq : (exp (1/2))^2=exp 1 := by
    rw [sq,←exp_add];norm_num
  apply (sq_eq_sq₀ crest_pos.le (by positivity)).mp
  rw [crest_value,div_pow,mul_pow,eq]
  ring

theorem crest_error (ha : ∀ i, 0<a i)
    (cost : 256*well (g c a (1/2)) 1 ≤ 0.000030)
    (paid : 16*turn (g c a (1/2)) 1 3 ≤ 0.000015) :
    amp (g c a (1/2)) 4 < 0.009 * Band.crest := by
  have h := recover c a ha 4
  rw [show (4:ℝ)/8 = 1/2 by norm_num] at h
  rw [←first c a ha] at paid
  have upper := crest_series (fun k => (budget c a ha k).trans cost) paid h
  rw [amp,show √(4:ℝ)=2 by norm_num,ref_value]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 < 64*exp (1/2)).le
  field_simp
  linarith

theorem near_error (ha : ∀ i, 0<a i)
    (cost : 256*well (g c a (1/2)) 1 ≤ 0.000030)
    {q : ℝ} (hq : 0≤q) (limit : q≤144) :
    |amp (g c a (1/2)) q| ≤ 0.11 * Band.crest := by
  have h := through_time (fun k => (budget c a ha k).trans cost)
    (by positivity : 0≤q/8) (recover c a ha q)
  have small : √q ≤ 12 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  rw [amp,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply le_trans (mul_le_mul small h (abs_nonneg _) (by norm_num))
  rw [ref_value]
  have ep := exp_small
  field_simp
  linarith

end RingLab.PressureMoments

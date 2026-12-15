import TurnOrder

/-! What does a finite budget exclude? The first theorem prices generic checks.
For spin, the hypotheses are opposite swirls with identical power histories.
The reference supply is an upper allowance, with no other energy at the probe. -/
noncomputable section
namespace RingLab.ChargeClock
open Real Set Filter
open scoped Topology
variable {a ν b t C η J h M x w : ℝ}

theorem count_cap (n : ℕ) (fee external : ℝ)
    (ha : 0<a) (hv : 0<ν) (hb : 0<b) (he : 0≤η)
    (paid : n*fee ≤ external + η * passage C a ν b) :
    n*fee ≤ external + η * (energy C a * (3*a^2/b^4)) := by
  exact paid.trans (by gcongr; exact (fixed_circle C ha hv hb).2)

theorem probe_sees_sign (v : ℝ) (hh : 0≤h) (hJ : 0<J)
    (paid : J ≤ earned C a ν b t)
    (probe : v^2 = speedSq C (width a ν t) (b^2))
    (success : ¬ common v (h/√J)) :
    h^2 < earned C a ν b t * speedSq C (width a ν t) (b^2) := by
  rw [← probe]
  exact ((distinguish v hh hJ).mp success).trans_le
    (mul_le_mul_of_nonneg_right paid (sq_nonneg _))

theorem signal_bound (hx : 0≤x) : x^4 * exp (-x) ≤ 256*exp (-4) := by
  have h : x/4 ≤ exp (x/4 - 1) := by linarith [add_one_le_exp (x/4-1)]
  have r : x ≤ 4 * exp (x/4 - 1) := by linarith
  calc
    _ ≤ (4*exp (x/4-1))^4 * exp (-x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx r 4) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ←exp_nat_mul, ←exp_add]
      norm_num
      ring_nf

theorem score_bound (hx : 0≤x) (hw : 0≤w) :
    score w x ≤ 6*(256*exp (-4)) := by
  have h := decreasing.antitoneOn (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
  have f : 0≤four w := by unfold four; positivity
  have m : four x-four w ≤ 6 := by rw [show four 0 = 6 by simp [four]] at h; linarith
  exact (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ x^4*exp (-x))).trans
    (mul_le_mul_of_nonneg_left (signal_bound hx) (by norm_num))

theorem credit_bound (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    earned C a ν b t * speedSq C (width a ν t) (b^2) ≤
      (384*exp (-4)/(π*b^10))*energy C a^2*a^4 := by
  have hs := positive ha hv ht
  rw [measured_score C ha hv hb ht]
  calc
    _ ≤ π*C^4/(256*b^10)*(6*(256*exp (-4))) :=
      mul_le_mul_of_nonneg_left (score_bound (by unfold z;positivity)
        (by unfold z;positivity)) (by positivity)
    _ = _ := by unfold energy;field_simp;ring

/-- A single width cutoff excludes every sampling time, even one chosen
after seeing the width. No uniform rate of approach for a chosen time is needed. -/
theorem eventually_no_sign (M : ℝ) (hv : 0<ν) (hb : 0<b) (hh : 0<h) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ C : ℝ, energy C a ≤ M →
    ∀ t ≥ 0, ∀ J : ℝ, 0<J → J ≤ earned C a ν b t →
    ∀ v : ℝ, v^2 = speedSq C (width a ν t) (b^2) → common v (h/√J) := by
  have co : ContinuousAt (fun a => (384*exp (-4)/(π*b^10))*M^2*a^4) (0:ℝ) := by fun_prop
  have small : Tendsto (fun a => (384*exp (-4)/(π*b^10))*M^2*a^4)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using co.continuousWithinAt (s:=Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, small.eventually (gt_mem_nhds (pow_pos hh 2))]
    with a ha low
  intro C cost t ht J hJ paid v probe
  by_contra won
  have g := probe_sees_sign v hh.le hJ paid probe won
  have en : 0 ≤ energy C a := by unfold energy;positivity
  have r := credit_bound C ha hv hb ht
  apply (not_lt_of_ge (le_of_lt low))
  exact g.trans_le (r.trans (by gcongr))

theorem twins (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    earned (-C) a ν b t = earned C a ν b t ∧
    v (-C) (width a ν t) b 0 = -v C (width a ν t) b 0 ∧
    (v C (width a ν t) b 0)^2 = speedSq C (width a ν t) (b^2) := by
  rw [work_to_date _ ha hv hb ht,work_to_date _ ha hv hb ht]
  refine ⟨by simp [scale],?_,?_⟩
  · unfold v ω;ring
  · simp [v,speedSq,mul_pow]

/-- This probe is specified at (b,0), and reads the signed vertical component.
Spend the entire positive credit at the time of the observation. -/
theorem exact_test (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b)
    (ht : 0≤t) (hh : 0≤h) (hj : 0<earned C a ν b t) :
    ¬ common (v C (width a ν t) b 0) (h/√(earned C a ν b t)) ↔
    h^2 < π*C^4/(256*b^10)*score (z a b) (z (width a ν t) b) := by
  rw [distinguish _ hh hj, (twins C ha hv hb ht).2.2, measured_score _ ha hv hb ht]

end RingLab.ChargeClock

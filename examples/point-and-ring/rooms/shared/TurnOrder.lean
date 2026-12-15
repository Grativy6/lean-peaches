import ChargeClock

/-! Compare a fluid maximum with the timing of a powered observation.
The two events can occur in either order. -/
noncomputable section
namespace RingLab.ChargeClock
open Real Set
variable {a b ν C t x y w : ℝ}

def u : ℝ := 1 + √3

theorem u_bounds : 2.7 < u ∧ u < 3 := by
  have r := sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h := sqrt_nonneg (3:ℝ)
  unfold u
  constructor <;> nlinarith

theorem u_pos : 0 < u := lt_trans (by norm_num) u_bounds.1

theorem u_eq : u^2 = 2*u+2 := by
  unfold u
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem clock_order (a : ℝ) (hb : 0<b) (hv : 0<ν) (hx : 0<x) (hy : 0<y) :
    clock a ν b x < clock a ν b y ↔ y < x := by
  rw [clock, clock, div_lt_div_iff_of_pos_right (by positivity), sub_lt_sub_iff_right,
    div_lt_div_iff₀ hx hy, mul_lt_mul_iff_right₀ (by positivity)]

theorem exterior_best (ha : 0<a) (hv : 0<ν) (hb : 0<b) (hc : C ≠ 0)
    (hw : u < z a b) :
    let stop := clock a ν b u
    let e := fun t => outside C (width a ν t) b
    0 < stop ∧ StrictMonoOn e (Icc 0 stop) ∧ StrictAntiOn e (Ici stop) := by
  let stop := clock a ν b u
  have hp := u_pos
  have pos : 0 < stop := by
    apply div_pos _ (by positivity)
    apply sub_pos.mpr
    rw [lt_div_iff₀ hp,mul_comm]
    exact (lt_div_iff₀ ha).mp hw
  have co (t : ℝ) (ht : 0≤t) := (balance C b (positive ha hv ht)).continuousAt
  have d (t : ℝ) (ht : 0≤t) :
      let v := deriv (fun r => outside C (width a ν r) b) t
      (0<v ↔ t<stop) ∧ (v<0 ↔ stop<t) := by
    have hs := positive ha hv ht
    let q := z (width a ν t) b
    have hq : 0<q := by unfold q z;positivity
    have h2 : 0<q+u-2 := by linarith [u_bounds.1]
    have poly : q^2-2*q-2 = (q-u)*(q+u-2) := by nlinarith [u_eq]
    have k : clock a ν b q = t := by
      rw [clock,show 2*b^2/q=width a ν t by unfold q z;field_simp]
      unfold width
      field_simp
      ring
    have c : 0<ν*gradMass C (width a ν t)*exp (-q)/2 := by unfold gradMass; positivity
    dsimp only
    rw [(balance C b hs).deriv, factor, poly]
    refine ⟨?_, ?_⟩
    · rw [mul_pos_iff_of_pos_left c,mul_pos_iff_of_pos_right h2,sub_pos]
      exact ((clock_order a hb hv hq hp).symm.trans (by rw [k]))
    · have l := clock_order a hb hv hp hq
      rw [k] at l
      constructor
      · intro neg
        apply l.mpr
        by_contra! h
        exact (not_lt.mpr (mul_nonneg c.le (mul_nonneg (sub_nonneg.mpr h) h2.le))) neg
      · intro h
        exact mul_neg_of_pos_of_neg c (mul_neg_of_neg_of_pos (sub_neg.mpr (l.mp h)) h2)
  refine ⟨pos, strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_⟩
  · exact fun t ht => (co t ht.1).continuousWithinAt
  · rw [interior_Icc]
    exact fun t ht => (d t ht.1.le).1.mpr ht.2
  · exact fun t ht => (co t (pos.le.trans ht)).continuousWithinAt
  rw [interior_Ici]
  exact fun t ht => (d t (pos.trans ht).le).2.mpr ht

theorem crossover_function : StrictMonoOn (fun w => slope w u) (Ici 0) := by
  intro x hx y hy hxy
  have p : 0<4-u := by linarith [u_bounds.2]
  unfold slope
  have h := decreasing hx hy hxy
  linarith [mul_pos p (sub_pos.mpr h)]

theorem negative_at_four : slope 4 u < 0 := by
  have h := slope_decreases 4 (show 2450659/1000000 ∈ Icc (0:ℝ) (min 4 4) by norm_num)
    (show u ∈ Icc 0 (min 4 4) from ⟨u_pos.le,by rw [min_self];linarith [u_bounds.2]⟩)
    (by linarith [u_bounds.1])
  exact lt_trans h bracket.2

theorem positive_at_eight : 0 < slope 8 u := by
  have h : (4-u)*(6+6*u+3*u^2+u^3)-u^4 = 16+4*u := by
    linear_combination (-2*u^2-3*u-4) * u_eq
  have r : 57 < exp (8-u) := by
    calc
      (57:ℝ) < (1/2+1)^10 := by norm_num
      _ ≤ (exp (1/2))^10 :=
        pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
      _ = exp (5:ℝ) := by rw [← exp_nat_mul]; norm_num
      _ < _ := exp_lt_exp.mpr (by linarith [u_bounds.2])
  apply (mul_pos_iff_of_pos_right (exp_pos 8)).mp
  rw [show slope 8 u * exp 8 = (16+4*u)*exp (8-u) - (4-u)*758 by
    rw [← h, exp_sub, slope, four, four, exp_neg, exp_neg]
    field_simp
    ring]
  nlinarith [u_bounds.1, mul_lt_mul_of_pos_left r (show 0<16+4*u by linarith [u_pos])]

theorem crossover :
    ∃ w ∈ Ioo (4:ℝ) 8, slope w u = 0 ∧
      ∀ v ≥ (0:ℝ), (slope v u < 0 ↔ v < w) ∧ (0 < slope v u ↔ w < v) := by
  have co : ContinuousOn (fun w => slope w u) (Icc 4 8) := by unfold slope four; fun_prop
  obtain ⟨w,⟨h4,h8⟩,hw⟩ := intermediate_value_Icc (by norm_num) co
    (show (0:ℝ) ∈ Icc _ _ from ⟨negative_at_four.le,positive_at_eight.le⟩)
  have hw' : w ∈ Ici (0:ℝ) := by exact le_trans (by norm_num) h4
  have in4 := negative_at_four
  have in8 := positive_at_eight
  refine ⟨w, ⟨lt_of_le_of_ne h4 ?_, lt_of_le_of_ne h8 ?_⟩,hw,?_⟩
  · rintro rfl;linarith
  · intro e;rw [e] at hw;linarith
  intro v hv
  have h := crossover_function.lt_iff_lt (mem_Ici.mpr hv) hw'
  have g := crossover_function.lt_iff_lt hw' (mem_Ici.mpr hv)
  simp only [hw] at h g
  exact ⟨h,g⟩

/-- Below the crossing in w, checking spin is best later than the exterior peak.
At the crossing the clocks coincide. Above, it is best earlier. -/
theorem order (a : ℝ) (hb : 0<b) (hv : 0<ν) (hw : u<w)
    (hx : x ∈ Ioo 0 (min 4 w)) (he : slope w x = 0) :
    (clock a ν b u < clock a ν b x ↔ slope w u < 0) ∧
    (clock a ν b x = clock a ν b u ↔ slope w u = 0) ∧
    (clock a ν b x < clock a ν b u ↔ 0 < slope w u) := by
  have hu : u ∈ Icc 0 (min 4 w) :=
    ⟨u_pos.le,le_min (by linarith [u_bounds.2]) hw.le⟩
  have hi := Ioo_subset_Icc_self hx
  have p := (slope_decreases w).lt_iff_gt hu hi
  have q := (slope_decreases w).lt_iff_gt hi hu
  rw [he] at p q
  rw [clock_order a hb hv u_pos hx.1,clock_order a hb hv hx.1 u_pos]
  refine ⟨p.symm,⟨?_,?_⟩,q.symm⟩
  · intro eq
    rcases lt_trichotomy (slope w u) 0 with l|e|r
    · exact ((clock_order a hb hv u_pos hx.1).mpr (p.mp l)).ne eq.symm |>.elim
    · exact e
    · exact ((clock_order a hb hv hx.1 u_pos).mpr (q.mp r)).ne eq |>.elim
  · intro hz
    rw [(slope_decreases w).injOn hi hu (he.trans hz.symm)]

end RingLab.ChargeClock

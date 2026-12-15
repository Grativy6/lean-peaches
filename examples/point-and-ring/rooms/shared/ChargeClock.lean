import Passage

/-! A detector with energy credited from outward work up to its sampling time.
This uses the passive reference solution as an accounting ceiling. An actual
energy-extracting instrument would require its own coupled equations. -/
noncomputable section
namespace RingLab.ChargeClock
open Real Set MeasureTheory

variable {a ν t b C x y w : ℝ}

def earned (C a ν b t : ℝ) := ∫ u in (0:ℝ)..t, power C ν (width a ν u) b

theorem work_to_date (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    earned C a ν b t = scale C b * (four (z (width a ν t) b) - four (z a b)) := by
  have pos (u : ℝ) (hu : u ∈ uIcc (0:ℝ) t) : 0 < width a ν u := by
    rw [uIcc_of_le ht] at hu
    exact positive ha hv hu.1
  have co : ContinuousOn (fun u => power C ν (width a ν u) b) (uIcc 0 t) := by
    intro u hu
    have h := (pos u hu).ne'
    unfold power gradMass z
    apply ContinuousAt.continuousWithinAt
    have f : ContinuousAt (width a ν) u := (width' a ν u).continuousAt
    fun_prop (disch := positivity)
  rw [earned, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => passage_rate C hb (pos u hu)) co.intervalIntegrable]
  rw [show width a ν 0=a by simp [width], mul_sub]

/-- At an oriented sensor, the two equal-energy candidates give values v and −v.
A reading can be consistent with both iff the error radius covers zero. -/
def common (v δ : ℝ) := ∃ r : ℝ, |r - v| ≤ δ ∧ |r + v| ≤ δ

theorem overlap (v δ : ℝ) : common v δ ↔ |v| ≤ δ := by
  constructor
  · rintro ⟨r, l, h⟩
    rw [abs_le] at l h ⊢
    constructor <;> linarith
  exact fun h => ⟨0, by simpa using h, by simpa using h⟩

theorem distinguish {h J : ℝ} (v : ℝ) (hh : 0≤h) (hJ : 0<J) :
    ¬ common v (h/√J) ↔ h^2 < J*v^2 := by
  rw [overlap, not_le, div_lt_iff₀ (sqrt_pos.2 hJ)]
  have e := sq_lt_sq₀ hh (show 0≤|v| * √J by positivity)
  rw [mul_pow,sq_abs,sq_sqrt hJ.le,mul_comm (v^2)] at e
  exact e.symm

/-- Work so far times squared speed, in the dimensionless variable x = 2b²/s.
w is its value at time zero. The physical clock runs toward smaller x. -/
def score (w x : ℝ) := (four x - four w) * (x^4 * exp (-x))
def slope (w x : ℝ) := (4-x)*(four x - four w) - x^4 * exp (-x)

theorem measured_score (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    earned C a ν b t * speedSq C (width a ν t) (b^2) =
      π*C^4/(256*b^10)*score (z a b) (z (width a ν t) b) := by
  have hs := positive ha hv ht
  rw [work_to_date C ha hv hb ht, speedSq, square, score, scale]
  unfold z
  field_simp
  ring

theorem score_diff (w x : ℝ) :
    HasDerivAt (score w) (x^3*exp (-x)*slope w x) x := by
  have h := hasDerivAt_id' x
  have d := ((four_diff x).sub_const (four w)).fun_mul ((h.fun_pow 4).fun_mul h.fun_neg.exp)
  convert d using 1 <;> first | rfl | (unfold slope;norm_num;ring)

theorem slope_diff (w x : ℝ) :
    HasDerivAt (slope w) (-(four x - four w) - 2*(4-x)*x^3*exp (-x)) x := by
  have h := hasDerivAt_id' x
  have d := ((h.const_sub 4).fun_mul ((four_diff x).sub_const (four w))).fun_sub
    ((h.fun_pow 4).fun_mul h.fun_neg.exp)
  convert d using 1 <;> first | rfl | (norm_num;ring)

theorem decreasing : StrictAntiOn four (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun u _ =>
    (four_diff u).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro u hu
  rw [(four_diff u).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (show 0<u from hu) 3)) (exp_pos _)

theorem slope_decreases (w : ℝ) : StrictAntiOn (slope w) (Icc 0 (min 4 w)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) (fun u _ =>
    (slope_diff w u).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro u hu
  obtain ⟨hu,hf⟩ := mem_Ioo.mp hu
  obtain ⟨h4,hw⟩ := lt_min_iff.mp hf
  have hp := decreasing (mem_Ici.mpr hu.le) (mem_Ici.mpr (hu.trans hw).le) hw
  rw [(slope_diff w u).deriv]
  have pos : 0 < 4-u := sub_pos.mpr h4
  exact sub_neg.mpr (lt_trans (neg_neg_of_pos (sub_pos.mpr hp)) (by positivity))

theorem slope_neg (hx : 0 < x) (hw : x≤w) (h4 : 4≤x) : slope w x < 0 := by
  have h : 0 ≤ four x - four w :=
    sub_nonneg.mpr (decreasing.antitoneOn (mem_Ici.mpr hx.le)
      (mem_Ici.mpr (hx.le.trans hw)) hw)
  exact sub_neg.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h4) h) (by positivity))

theorem interior_peak (hw : 0<w) :
    ∃ x ∈ Ioo 0 (min 4 w), slope w x = 0 := by
  have ht : 0 < min 4 w := lt_min (by norm_num) hw
  have pos : 0 < slope w 0 := by
    have h := decreasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw.le) hw
    unfold slope
    norm_num
    linarith
  have neg : slope w (min 4 w) < 0 := by
    rcases le_total w 4 with h|h
    · rw [min_eq_right h, slope, sub_self, mul_zero, zero_sub]
      exact neg_neg_of_pos (by positivity)
    exact slope_neg ht (min_le_right ..) (by rw [min_eq_left h])
  obtain ⟨x, ⟨hx,hu⟩, he⟩ := intermediate_value_Icc' ht.le
    (fun x _ => (slope_diff w x).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc _ _ from ⟨neg.le, pos.le⟩)
  exact ⟨x,⟨lt_of_le_of_ne hx (by rintro rfl;linarith),
    lt_of_le_of_ne hu (by intro h;rw [h] at he;linarith)⟩,he⟩

theorem unique_best (hx : x ∈ Ioo 0 (min 4 w)) (he : slope w x = 0)
    (hy : y ∈ Icc 0 w) (hne : y ≠ x) : score w y < score w x := by
  have hx' := Ioo_subset_Icc_self hx
  have h := slope_decreases w
  have xw : x<w := (lt_min_iff.mp hx.2).2
  have rising : StrictMonoOn (score w) (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun u _ => (score_diff w u).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro u hu
    have p := h (show u ∈ Icc 0 (min 4 w) from
      ⟨hu.1.le,hu.2.le.trans hx'.2⟩) hx' hu.2
    rw [he] at p
    rw [(score_diff w u).deriv]
    exact mul_pos (mul_pos (pow_pos hu.1 _) (exp_pos _)) p
  have falling : StrictAntiOn (score w) (Icc x w) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun u _ => (score_diff w u).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro u hu
    have pu := hx.1.trans hu.1
    rw [(score_diff w u).deriv]
    apply mul_neg_of_pos_of_neg (mul_pos (pow_pos pu _) (exp_pos _))
    rcases le_total 4 u with h4|h4
    · exact slope_neg pu hu.2.le h4
    have p := h hx' (show u ∈ Icc 0 (min 4 w) from
      ⟨pu.le,le_min h4 hu.2.le⟩) hu.1
    rwa [he] at p
  rcases lt_or_gt_of_ne hne with l|l
  · exact rising ⟨hy.1,l.le⟩ ⟨hx'.1,le_rfl⟩ l
  exact falling ⟨le_rfl,xw.le⟩ ⟨l.le,hy.2⟩ l

def clock (a ν b x : ℝ) := (2*b^2/x - a)/(4*ν)

theorem best_time (ha : 0<a) (hv : 0<ν) (hb : 0<b) (hc : C ≠ 0)
    (hx : x ∈ Ioo 0 (min 4 (z a b))) (he : slope (z a b) x = 0) :
    let best := clock a ν b x
    let credit := fun t => earned C a ν b t * speedSq C (width a ν t) (b^2)
    0 < best ∧ ∀ t ≥ 0, t ≠ best → credit t < credit best := by
  have xp := hx.1
  have hxw : x < 2*b^2/a := (lt_min_iff.mp hx.2).2
  have pos : 0 < clock a ν b x := by
    apply div_pos _ (by positivity)
    apply sub_pos.mpr
    rw [lt_div_iff₀ xp,mul_comm]
    exact (lt_div_iff₀ ha).mp hxw
  have eqn : z (width a ν (clock a ν b x)) b = x := by
    rw [z,show width a ν (clock a ν b x)=2*b^2/x by unfold width clock; field_simp; ring]
    field_simp
  refine ⟨pos, ?_⟩
  intro t ht hn
  have hs := positive ha hv ht
  have hy : z (width a ν t) b ∈ Icc 0 (z a b) := by
    unfold z
    exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) ha
      (le_add_of_nonneg_right (by positivity))⟩
  have ne : z (width a ν t) b ≠ x := by
    intro e
    apply hn
    rw [clock, ←e, z, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity : 2*b^2≠0)]
    unfold width
    field_simp
    ring
  dsimp only
  rw [measured_score C ha hv hb ht, measured_score C ha hv hb pos.le, eqn]
  exact mul_lt_mul_of_pos_left (unique_best hx he hy ne) (by positivity)

theorem scaled_slope (x : ℝ) :
    slope 4 x * exp 4 =
      ((4-x)*(6+6*x+3*x^2+x^3)-x^4) * (exp ((4-x)/2))^2 - (4-x)*142 := by
  rw [sq (exp _), ← exp_add, show (4-x)/2+(4-x)/2= -x+4 by ring, exp_add, slope, four, four,
    exp_neg (4:ℝ)]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem bracket :
    0 < slope 4 (2450658/1000000) ∧ slope 4 (2450659/1000000) < 0 := by
  constructor
  · have e := abs_le.mp (exp_bound (x:=(4-2450658/1000000)/2) (by norm_num)
      (n:=12) (by norm_num))
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    apply (mul_pos_iff_of_pos_right (exp_pos 4)).mp
    rw [scaled_slope]
    norm_num
    nlinarith only [e.1, exp_pos ((4-2450658/1000000)/2)]
  · have e := abs_le.mp (exp_bound (x:=(4-2450659/1000000)/2) (by norm_num)
      (n:=12) (by norm_num))
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    apply (mul_lt_mul_iff_left₀ (exp_pos 4)).mp
    rw [zero_mul]
    rw [scaled_slope]
    norm_num
    nlinarith only [e.2, exp_pos ((4-2450659/1000000)/2)]

theorem reference_best {C : ℝ} (hc : C ≠ 0) :
    let credit := fun t => earned C 2 (1/2) 2 t * speedSq C (width 2 (1/2) t) (2^2)
    ∃ T ∈ Ioo (632214/1000000:ℝ) (632215/1000000:ℝ),
      ∀ t ≥ 0, t ≠ T → credit t < credit T := by
  have co : ContinuousOn (slope 4) (Icc (2450658/1000000) (2450659/1000000)) :=
    fun u _ => (slope_diff 4 u).continuousAt.continuousWithinAt
  obtain ⟨x, ⟨lo, hi⟩, he⟩ := intermediate_value_Icc' (by norm_num) co
    (show (0:ℝ) ∈ Icc _ _ from ⟨bracket.2.le, bracket.1.le⟩)
  have hx : x ∈ Ioo 0 (min 4 (z 2 2)) := by
    norm_num [z]; constructor <;> linarith
  have h : slope (z 2 2) x = 0 := by norm_num [z];exact he
  refine ⟨clock 2 (1/2) 2 x, ?_, (best_time (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num) hc hx h).2⟩
  have xp := hx.1
  unfold clock
  constructor <;> field_simp <;> linarith

end RingLab.ChargeClock

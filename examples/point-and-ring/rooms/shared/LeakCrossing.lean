import LeakClock

/-! Holding dimensionless loss fixed, vary the initial squared width.
Crossover occurs when the optimum reaches ChargeClock.u = 1 + √3. -/
noncomputable section
namespace RingLab.Leak
open Real Set MeasureTheory
open ChargeClock
open scoped Topology

variable {k l w x y : ℝ}

theorem falling (hk : 0≤k) : StrictAntiOn (fun w => test k w ChargeClock.u) (Ici ChargeClock.u) := by
  have pd : 0<k+d ChargeClock.u := by
    have := u_pos
    have gap : 0<4-ChargeClock.u := by linarith [u_bounds.2]
    unfold d
    positivity
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · intro w hw
    have hw' : ChargeClock.u ≤ w := hw
    have h := intervalIntegral.integral_hasDerivAt_right (f_int k u_pos hw')
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy => f_cont k (show 0<y from hy)) w (u_pos.trans_le hw'))
      (f_cont k (u_pos.trans_le hw'))
    exact ((h.const_mul (k+d ChargeClock.u)).const_sub (ChargeClock.u^2*f k ChargeClock.u)).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro w hw
  have hw' : ChargeClock.u < w := hw
  have h := intervalIntegral.integral_hasDerivAt_right (f_int k u_pos hw'.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun y hy => f_cont k (show 0<y from hy)) w (u_pos.trans hw'))
    (f_cont k (u_pos.trans hw'))
  have e : HasDerivAt (fun v => test k v ChargeClock.u) (-((k+d ChargeClock.u)*f k w)) w :=
    (h.const_mul (k+d ChargeClock.u)).const_sub (ChargeClock.u^2*f k ChargeClock.u)
  rw [e.deriv]
  exact neg_neg_of_pos (mul_pos pd (f_pos k (u_pos.trans hw')))

theorem at_eight (hk : 0≤k) : test k 8 ChargeClock.u < 0 := by
  have h : ChargeClock.u < 8 := by linarith [u_bounds.2]
  have e : test 0 8 ChargeClock.u < 0 := by
    rw [no_loss u_pos h.le]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos u_pos) positive_at_eight
  rcases hk.eq_or_lt with rfl|h0
  · exact e
  exact advance u_pos h h0 e.le

theorem crossing (hk : 0≤k) : ∃! w, Peak k w ChargeClock.u := by
  have he : ChargeClock.u<8 := by linarith [u_bounds.2]
  have co : ContinuousOn (fun w => test k w ChargeClock.u) (Icc ChargeClock.u 8) := by
    intro w hw
    have h := intervalIntegral.integral_hasDerivAt_right (f_int k u_pos hw.1)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy => f_cont k (show 0<y from hy)) w (u_pos.trans_le hw.1))
      (f_cont k (u_pos.trans_le hw.1))
    exact ((h.const_mul (k+d ChargeClock.u)).const_sub (ChargeClock.u^2*f k ChargeClock.u)).continuousAt.continuousWithinAt
  have pos := Leak.at_start k u_pos
  obtain ⟨w,⟨a,_⟩,e⟩ := intermediate_value_Icc' he.le co
    (show (0:ℝ) ∈ Icc _ _ from ⟨(at_eight hk).le,pos.le⟩)
  have uw : ChargeClock.u<w := lt_of_le_of_ne a (fun r => by rw [← r] at e;linarith)
  exact ⟨w,⟨⟨u_pos,uw⟩,e⟩,fun z hz =>
    (falling hk).injOn (mem_Ici.mpr hz.1.2.le) (mem_Ici.mpr a) (hz.2.trans e.symm)⟩

theorem width_increases (hk : 0≤k) (h : k<l) (p : Peak k w ChargeClock.u) (q : Peak l y ChargeClock.u) :
    2/w < 2/y := by
  have r := advance u_pos p.1.2 h p.2.le
  have hit : test l w ChargeClock.u < test l y ChargeClock.u := by rw [q.2];exact r
  have yw : y<w := ((falling (hk.trans h.le)).lt_iff_gt
    (mem_Ici.mpr p.1.2.le) (mem_Ici.mpr q.1.2.le)).mp hit
  exact div_lt_div_of_pos_left (by norm_num) (u_pos.trans q.1.2) yw

theorem ordering (hk : 0≤k) (cross : Peak k w ChargeClock.u) (hy : ChargeClock.u<y) (p : Peak k y x) :
    (elapsed y ChargeClock.u < elapsed y x ↔ y < w) ∧
    (elapsed y ChargeClock.u = elapsed y x ↔ y = w) ∧
    (elapsed y x < elapsed y ChargeClock.u ↔ w < y) := by
  have a : ChargeClock.u ∈ Ioc 0 y := ⟨u_pos,hy.le⟩
  have xx := p.1.1
  have f := falling hk
  have q := sides hk p a
  have e : y=w ↔ x=ChargeClock.u := by
    constructor
    · rintro rfl
      rcases lt_trichotomy x ChargeClock.u with g|g|g
      · exact ((q.2 g).ne cross.2.symm).elim
      · exact g
      exact ((q.1 g).ne cross.2).elim
    · rintro rfl
      exact f.injOn (mem_Ici.mpr hy.le) (mem_Ici.mpr cross.1.2.le) (p.2.trans cross.2.symm)
  have a1 : y<w → x<ChargeClock.u := by
    intro h
    have t := f (mem_Ici.mpr hy.le) (mem_Ici.mpr cross.1.2.le) h
    change test k w ChargeClock.u < test k y ChargeClock.u at t
    rw [cross.2] at t
    refine lt_of_le_of_ne (le_of_not_gt fun g => lt_asymm t (q.1 g)) ?_
    exact fun g => h.ne (e.mpr g)
  have b1 : w<y → ChargeClock.u<x := by
    intro h
    have t := f (mem_Ici.mpr cross.1.2.le) (mem_Ici.mpr hy.le) h
    change test k y ChargeClock.u < test k w ChargeClock.u at t
    rw [cross.2] at t
    refine lt_of_le_of_ne (le_of_not_gt fun g => lt_asymm t (q.2 g)) ?_
    exact fun g => h.ne (e.mpr g.symm).symm
  unfold elapsed
  rcases lt_trichotomy y w with g|g|g
  · have t := one_div_lt_one_div_of_lt xx (a1 g)
    exact ⟨iff_of_true (by linarith) g, iff_of_false (by linarith) g.ne,
      iff_of_false (by linarith) g.not_gt⟩
  · rw [e.mp g,g];simp
  have t := one_div_lt_one_div_of_lt u_pos (b1 g)
  exact ⟨iff_of_false (by linarith) g.not_gt, iff_of_false (by linarith) g.ne.symm,
    iff_of_true (by linarith) g⟩

end RingLab.Leak

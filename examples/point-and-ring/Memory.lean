import Threshold

/-! A continuous threshold recorder and a pair of photographs.
The recorder keeps only the instant and radius of the final detection.
All detectors measure the instantaneous peak of the unscaled field. -/
noncomputable section
namespace RingLab
open Real Filter Topology CleanPeaches.CorpusReceipt
variable {t δ : ℝ}

theorem calibrated (ht : 0≤t) (w : Start) :
    V2 t w = w.C^2 / (2 * exp 1 * (width w.a w.ν t)^3) := by
  have pos := positive w.positive w.viscous ht
  unfold V2 peakSq width
  rw [exp_neg]
  field_simp

theorem dimmer {b : ℝ} (ht : 0≤t) (hb : t<b) (w : Start) : V2 b w < V2 t w := by
  have hw := positive w.positive w.viscous ht
  have grow : width w.a w.ν t < width w.a w.ν b := by
    unfold width
    exact add_lt_add_right (mul_lt_mul_of_pos_left hb (mul_pos (by norm_num) w.viscous)) _
  rw [calibrated ht w,calibrated (ht.trans hb.le) w]
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero w.active) (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ grow hw.le (by decide)) (by positivity))

def Last (δ t : ℝ) (w : Start) :=
  seen δ t w = some (R2 t w) ∧ ∀ b>t, seen δ b w = none

theorem last_iff (ht : 0≤t) (w : Start) : Last δ t w ↔ V2 t w = δ^2 := by
  constructor
  · rintro ⟨yes,no⟩
    have ge : δ^2 ≤ V2 t w := by simpa [seen] using yes
    apply le_antisymm _ ge
    by_contra! h
    have p := positive w.positive w.viscous ht
    have cont : ContinuousAt (fun b => V2 b w) t := by
      unfold V2 peakSq width
      fun_prop (disch := (unfold width at p; positivity))
    have event : ∀ᶠ b in 𝓝[>] t, δ^2 < V2 b w :=
      cont.continuousWithinAt.tendsto.eventually (lt_mem_nhds h)
    obtain ⟨b,hb,hv⟩ := (event.and self_mem_nhdsWithin).exists
    have bad := no b hv
    rw [seen, if_pos hb.le] at bad
    contradiction
  intro eq
  refine ⟨if_pos eq.ge, fun b hb => hidden w ?_⟩
  exact (dimmer ht hb w).trans_eq eq

/-- The detector must have a positive cutoff and see the initial peak. -/
theorem records (w : Start) (hd : 0<δ) (first : δ^2 ≤ V2 0 w) :
    ∃ t ≥ (0:ℝ), Last δ t w := by
  have top : Tendsto (fun t => width w.a w.ν t) atTop atTop := by
    have go := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
      (mul_pos (by norm_num : (0:ℝ)<4) w.viscous)
    exact tendsto_const_nhds.add_atTop go
  have vanishes : Tendsto (fun t => V2 t w) atTop (𝓝 0) := by
    have den := ((tendsto_pow_atTop (α:=ℝ) (by decide : (3:ℕ)≠0)).comp top).const_mul_atTop
      (show 0<2*exp 1 by positivity)
    have lim : Tendsto (fun t => w.C^2/(2*exp 1*(width w.a w.ν t)^3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop den
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (calibrated ht w).symm
  obtain ⟨b,hb,lo⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (vanishes.eventually (gt_mem_nhds (sq_pos_of_pos hd)))).exists
  have co : ContinuousOn (fun t => V2 t w) (Set.Icc 0 b) := by
    intro t h
    have p := positive w.positive w.viscous h.1
    apply ContinuousAt.continuousWithinAt
    unfold V2 peakSq width
    fun_prop (disch := (unfold width at p; positivity))
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' hb co (show δ^2 ∈ Set.Icc _ _ from ⟨lo.le,first⟩)
  exact ⟨x,hx.1,(last_iff hx.1 w).mpr eq⟩

def recover (δ t ν radiusSq : ℝ) := 2*π*exp 1 * δ^2*(radiusSq)^3/(2*radiusSq-4*ν*t)^2

theorem initial_from_last (w : Start) (ht : 0≤t) (last : Last δ t w) :
    E 0 w = recover δ t w.ν (R2 t w) := by
  have h := (last_iff ht w).mp last
  rw [calibrated ht w] at h
  have hs := positive w.positive w.viscous ht
  have ha := w.positive
  unfold recover
  rw [←initial w t,←h]
  unfold R2 E energy
  rw [show width w.a w.ν 0=w.a by simp [width]]
  field_simp
  norm_num

def snapshots (w : Start) := (seen (1/50) 0 w,seen (1/50) 8 w)

/-- Before and after can agree even though the crossing times differ. -/
theorem too_sparse : snapshots unitRun = snapshots twiceRun ∧ E 0 unitRun ≠ E 0 twiceRun := by
  have ac (w : Start) (x : ℝ) (hx : 0≤x) :
      (1/50:ℝ)^2 ≤ V2 x w ↔ (1/50:ℝ)^2*(2*exp 1*(width w.a w.ν x)^3) ≤ w.C^2 := by
    have hp := positive w.positive w.viscous hx
    rw [calibrated hx w,le_div_iff₀ (by positivity)]
  have p := Real.exp_one_gt_d9
  have q := Real.exp_one_lt_three
  constructor
  · simp only [snapshots,seen,ac _ 0 le_rfl,ac _ 8 (by norm_num)]
    norm_num [twiceRun,unitRun,width,R2]
    split_ifs <;> simp <;> linarith
  have g : 0 < E 0 unitRun := by norm_num [E,unitRun,width,energy];positivity
  linarith [collision.2 0]

end RingLab

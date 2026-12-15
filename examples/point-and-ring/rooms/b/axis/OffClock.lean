import AlignedAxis

/-! A two-width competitor at EVERY other nonnegative time.
All observations and the peak predicate use the board's actual worlds. -/
noncomputable section
namespace RingLab.Axis
open Real Set MeasureTheory RingLab.Mixture CleanPeaches.Layer

def narrow : Flow := fun t => ω 1 (width 1 (1/2) t)

theorem realize_narrow : Realized narrow := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,fun _ => by norm_num,?_⟩
  funext t q; simp [g,narrow]

def pin (c : ℝ) : Flow :=
  (1+2*c)^2 • narrow + (-((2+2*c)^2)) • classic

theorem realize_pin (c : ℝ) : Realized (pin c) :=
  plus (times _ realize_narrow) (times _ realized_classic)

/-- The change in the axis reading vanishes at exactly one time. -/
theorem pin_axis {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    pin c t 0 = 0 ↔ t=c := by
  have e : pin c t 0 = ((1+2*c)/(1+2*t))^2 - ((2+2*c)/(2+2*t))^2 := by
    simp [pin,narrow,classic,ω,width,div_pow]
    ring
  rw [e,sub_eq_zero,sq_eq_sq₀ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem stationary {F : ℝ → ℝ} {m : ℝ} (d : HasDerivAt F m 4)
    (top : PeakAtFour F) : F 4 + 8*m = 0 := by
  by_cases zero : F 4 = 0
  · have loc : IsLocalMax F 4 := by
      apply Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (0:ℝ)<4))
      intro q hq
      have pos : 0 < q := hq
      have h := top q pos.le
      rw [Mixture.speed,Mixture.speed,zero] at h
      by_contra! bad
      have ne : F q ≠ 0 := by linarith
      have := mul_pos pos (sq_pos_of_ne_zero ne)
      linarith
    rw [zero,loc.hasDerivAt_eq_zero d]
    ring
  have loc : IsLocalMax (Mixture.speed F) 4 :=
    Filter.eventually_of_mem (Ici_mem_nhds (by norm_num : (0:ℝ) < 4)) fun q hq => top q hq
  have u := (hasDerivAt_id' (4:ℝ)).fun_mul (d.fun_pow 2)
  have h : HasDerivAt (Mixture.speed F) (F 4 * (F 4 + 8*m)) 4 := by
    convert u using 1 <;> first | rfl | (norm_num;ring)
  exact (mul_eq_zero.mp (loc.hasDerivAt_eq_zero h)).resolve_left zero

theorem no_peak {c z : ℝ} (hc : 0 ≤ c) (hz : z ≠ 0) :
    ¬PeakAtFour ((classic + z • pin c) 3) := by
  have n : narrow 3 = ω 1 7 := by unfold narrow; norm_num [width]
  let a := (1+2*c)^2
  let b := -((2+2*c)^2)
  have a0 : 0 < a := by unfold a; positivity
  have pos : 0 < ω 1 7 4 := by unfold ω; positivity
  have d := (first 1 8 4).fun_add
    ((((first 1 7 4).const_mul a).fun_add ((first 1 8 4).const_mul b)).const_mul z)
  intro h
  simp only [Pi.add_apply,Pi.smul_apply,pin,at_three,n] at h
  have e := stationary d h
  have bad : z * a * ω 1 7 4 = 0 := by
    linarith
  exact (mul_ne_zero (mul_ne_zero hz a0.ne') pos.ne') bad

theorem miss {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (ne : c ≠ matchTime s) :
    ∃ F : World, spin c F = spin c original ∧ total s F = total s original ∧ ¬peak F := by
  have h := realize_pin c
  have cross_ne : overlap (pin c) s ≠ 0 := by
    rw [cross_axis hs h]
    exact mul_ne_zero (by positivity) (mt (pin_axis hc (by unfold matchTime; positivity)).mp ne.symm)
  have energy_ne : energyAt (pin c) s ≠ 0 := fun e => cross_ne (null_energy hs h e)
  let z := -2*overlap (pin c) s / energyAt (pin c) s
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) cross_ne) energy_ne
  let F : World := ⟨classic + z • pin c, plus realized_classic (times z h)⟩
  refine ⟨F,?_,?_,no_peak hc hz⟩
  · rw [axial,axial]
    change classic c 0 + z * pin c c 0 = classic c 0
    rw [(pin_axis hc hc).mpr rfl];ring
  · change energyAt (classic + z • pin c) s = energyAt classic s
    rw [expand hs realized_classic h]
    have id : z * energyAt (pin c) s = -2*dot classic (pin c) s :=
      div_mul_cancel₀ _ energy_ne
    linear_combination z * id

theorem open_elsewhere {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (ne : c ≠ matchTime s) :
    OpenAt (spin c) (total s) peak original ∧
    ¬ CleanPeaches.CorpusReceipt.Decodes (spin c) peak (total s) := by
  obtain ⟨F,p,q,h⟩ := miss hs hc ne
  exact that_does_not_follow (x:=original) (y:=F) p.symm q.symm
    (sound (aligned hs)) h

theorem clock_iff {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Permits (spin c) (total s) peak original ↔ c = 1+2*s := by
  constructor
  · exact fun ok => Classical.byContradiction fun ne => (open_elsewhere hs hc ne).1.1 ok
  · rintro rfl
    exact aligned hs

#print axioms stationary
#print axioms pin_axis
#print axioms miss
#print axioms open_elsewhere
#print axioms clock_iff
end RingLab.Axis

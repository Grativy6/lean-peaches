import BandMargin

/-! The peak of a delayed equality profile at time three, for pressure
time at most three. Compare its squared radius with an arbitrary mark. -/
noncomputable section
namespace RingLab.Delayed
open Real Set Filter RingLab.Mixture RingLab.Band
open scoped Topology

def wave (a v w z q : ℝ) := a*exp (-q/(2*v)-w*q)*(exp (w*q)-z)
def test (v w z q : ℝ) := (1-v/q)*(exp (w*q)-z)

def winner (F : ℝ → ℝ) (q : ℝ) :=
  0 ≤ q ∧ ∀ x ≥ (0:ℝ), Mixture.speed F x ≤ Mixture.speed F q

variable {a v w z q : ℝ}

theorem rate_wave (a v w z q : ℝ) :
    HasDerivAt (Mixture.speed (wave a v w z))
      (wave a v w z q * (a*exp (-q/(2*v)-w*q)) *
        ((1-q/v)*(exp (w*q)-z)+2*q*w*z)) q := by
  have id := hasDerivAt_id' q
  have f := (((id.fun_neg.div_const (2*v)).fun_sub (id.const_mul w)).exp.const_mul a).fun_mul
    (((id.const_mul w).exp).sub_const z)
  convert id.fun_mul (f.fun_pow 2) using 1 <;> try rfl
  unfold wave
  norm_num
  ring

theorem wave_pos (ha : 0<a) (hw : 0<w) (top : z≤1) (hq : 0<q) :
    0 < wave a v w z q := by
  have h := top.trans_lt (one_lt_exp_iff.mpr (mul_pos hw hq))
  exact mul_pos (by positivity) (sub_pos.mpr h)

theorem has_best (W : World) (pos : 0 < Mixture.speed (W.val 3) 1) :
    ∃ q, winner (W.val 3) q := by
  obtain ⟨F,h⟩ := W
  obtain ⟨ι,fi,c,b,valid,rfl⟩ := h
  let S := Mixture.speed (g c b (1/2) 3)
  have cont : Continuous (g c b (1/2) 3) :=
    continuous_iff_continuousAt.mpr fun y => (radial_first c b _ _ y).continuousAt
  have co : Continuous S := by unfold S Mixture.speed; fun_prop
  have hlim : Tendsto S atTop (𝓝 0) := RingLab.Band.decay c b valid (by norm_num)
  obtain ⟨R,large⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds pos))
  have one : (1:ℝ) ∈ Icc 0 (max 1 R) := ⟨by norm_num,le_max_left ..⟩
  obtain ⟨m,hm,best⟩ := isCompact_Icc.exists_isMaxOn ⟨1,one⟩ co.continuousOn
  refine ⟨m,hm.1,?_⟩
  intro x hx
  rcases le_total x (max 1 R) with h|h
  · exact best ⟨hx,h⟩
  · exact (large x ((le_max_right ..).trans h)).le.trans (best one)

theorem above (ha : 0<a) (hv : 0<v) (hw : 0<w) (hz : 0<z) (top : z≤1)
    (best : winner (wave a v w z) q) :
    v < q ∧ test v w z q = 2*v*w*z := by
  have hq : 0 < q := by
    rcases best.1.eq_or_lt with e|positive
    · have h := best.2 1 (by norm_num)
      have p := wave_pos (v:=v) ha hw top (by norm_num : (0:ℝ)<1)
      rw [←e,Mixture.speed,Mixture.speed] at h
      nlinarith only [h,sq_pos_of_pos p]
    exact positive
  have localMax : IsLocalMax (Mixture.speed (wave a v w z)) q :=
    eventually_of_mem (Ici_mem_nhds hq) fun x hx => best.2 x hx
  have crit := localMax.hasDerivAt_eq_zero (rate_wave a v w z q)
  have mulpos : 0 < wave a v w z q * (a * exp (-q/(2*v)-w*q)) :=
    mul_pos (wave_pos ha hw top hq) (by positivity)
  have root := (mul_eq_zero.mp crit).resolve_left mulpos.ne'
  have eq : test v w z q = 2*v*w*z := by
    unfold test
    field_simp at root ⊢
    linarith only [root]
  refine ⟨?_,eq⟩
  by_contra! no
  have h : 1-v/q ≤ 0 := sub_nonpos.mpr ((one_le_div hq).mpr no)
  have h' := top.trans_lt (one_lt_exp_iff.mpr (mul_pos hw hq))
  have bad := mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr h'.le)
  change test v w z q ≤ 0 at bad
  rw [eq] at bad
  exact (by positivity : 0 < 2*v*w*z).not_ge bad

theorem test_increasing (hv : 0<v) (hw : 0<w) (top : z≤1) :
    StrictMonoOn (test v w z) (Ioi v) := by
  intro x hx y hy h
  have a : v<x := hx
  have b := hv.trans a
  have l : 0 < 1-v/x := sub_pos.mpr ((div_lt_one b).mpr a)
  have r : 0 < exp (w*x)-z := sub_pos.mpr (top.trans_lt (one_lt_exp_iff.mpr (mul_pos hw b)))
  have grow : 1-v/x < 1-v/y := sub_lt_sub_left
    (div_lt_div_of_pos_left hv b h) 1
  have exp_grow : exp (w*x)-z < exp (w*y)-z :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hw)) _
  exact mul_lt_mul grow exp_grow.le r (l.trans grow).le

theorem compare_mark (ha : 0<a) (hv : 0<v) (hw : 0<w) (hz : 0<z) (top : z≤1)
    (best : winner (wave a v w z) q) {b : ℝ} (hb : v<b) :
    (q < b ↔ 2*v*w*z < test v w z b) ∧ (b < q ↔ test v w z b < 2*v*w*z) := by
  obtain ⟨h,eq⟩ := above ha hv hw hz top best
  have mono := test_increasing hv hw top
  rw [←eq]
  exact ⟨(mono.lt_iff_lt h hb).symm,(mono.lt_iff_lt hb h).symm⟩

theorem sole (ha : 0<a) (hv : 0<v) (hw : 0<w) (hz : 0<z) (top : z≤1)
    {r : ℝ} (left : winner (wave a v w z) q) (right : winner (wave a v w z) r) : q=r := by
  obtain ⟨h,e⟩ := above ha hv hw hz top left
  obtain ⟨p,f⟩ := above ha hv hw hz top right
  exact (test_increasing hv hw top).injOn h p (e.trans f.symm)

#print axioms rate_wave
#print axioms wave_pos
#print axioms has_best
#print axioms above
#print axioms test_increasing
#print axioms compare_mark
#print axioms sole
end RingLab.Delayed

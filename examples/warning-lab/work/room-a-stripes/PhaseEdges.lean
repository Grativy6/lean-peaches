import BaseSegment

noncomputable section
namespace Stripes.Phase
open Metric Filter Real Polynomial Window.Settling

theorem large_polynomial {k : ℕ} (hk : 0 < k) (M : ℝ) :
    ∃ B > 0, ∀ z : ℂ, B ≤ ‖z‖ → M < ‖F k z‖ := by
  let p := (cleared k).map (Int.castRingHom ℂ)
  have mon : p.Monic := (cleared_degree k).1.map _
  have deg : p.natDegree=k := ((cleared_degree k).1.natDegree_map _).trans (cleared_degree k).2
  have high : 0 < p.degree := by rw [degree_eq_natDegree mon.ne_zero,deg];exact_mod_cast hk
  have grow := p.tendsto_norm_atTop high (z:=fun x : ℂ => x)
    (Filter.tendsto_comap (x:=atTop) (f:=fun x : ℂ => ‖x‖))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_comap.mp
    (grow.eventually (eventually_gt_atTop M)))
  refine ⟨max 1 b,by positivity,?_⟩
  intro z h
  have ok := hb ‖z‖ ((le_max_right _ _).trans h) z rfl
  rw [F,aeval_def,←eval_map]
  exact ok

theorem far {k : ℕ} (hk : 0 < k) :
    ∃ B > 0, ∀ z : ℂ, z.re ≤ 2*k → B ≤ ‖z‖ → 0 < excess k z := by
  obtain ⟨B,pos,h⟩ := large_polynomial hk (2*((k.factorial:ℝ)*Real.exp (2*k*L)))
  refine ⟨B,pos,?_⟩
  intro z left big
  have le : ‖goalValue k z‖ ≤ (k.factorial:ℝ)*Real.exp (2*k*L) := by
    rw [goal_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right left L_pos.le)) (by positivity)
  have g : 2*‖goalValue k z‖ < ‖F k z‖ := by linarith [h z big]
  rw [excess,remainder_identity]
  change 0 < ‖goalValue k z - F k z‖ - ‖goalValue k z‖
  have triangle := norm_sub_le (goalValue k z) (goalValue k z - F k z)
  rw [sub_sub_cancel] at triangle
  linarith

/-- Keep a small strip above the positive real segment strictly
    below the modulus target, extending slightly to the left of zero. -/
theorem strip (k : ℕ) :
    ∃ δ > 0, ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 2*k →
        0 ≤ z.im → z.im ≤ δ → excess k z < 0 := by
  let S := (Complex.ofReal '' Set.Icc (0:ℝ) (2*k))
  have compact : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have inside : S ⊆ {z | excess k z < 0} := by
    rintro _ ⟨x,hx,rfl⟩
    exact real_segment k x hx.1
  obtain ⟨r,pos,openSet⟩ := compact.exists_thickening_subset_open
    (isOpen_lt (excess_cont k) continuous_const) inside
  refine ⟨r/3,by positivity,?_⟩
  intro z lo hi above below
  apply openSet
  apply mem_thickening_iff.mpr
  let u := max 0 z.re
  have ux : u ∈ Set.Icc (0:ℝ) (2*k) :=
    ⟨le_max_left _ _,max_le (by positivity) hi⟩
  refine ⟨(u:ℂ),⟨u,ux,rfl⟩,?_⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,sub_zero,abs_of_nonneg above]
  have hu : |z.re-u| ≤ r/3 := by
    unfold u
    rw [abs_le]
    rcases le_total 0 z.re with h|h
    · rw [max_eq_right h];constructor <;> linarith
    · rw [max_eq_left h];constructor <;> linarith
  linarith

theorem thin (k : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ((k:ℝ)+1)*(ε/δ)+L*ε < π := by
  let a := ((k:ℝ)+1)/δ + L
  have plus : 0 < a := add_pos (by positivity) L_pos
  let ε := min δ (π/2/a)
  have e : 0 < ε := lt_min pos (div_pos (half_pos Real.pi_pos) plus)
  have top : ε*a ≤ π/2 := (le_div_iff₀ plus).mp (min_le_right _ _)
  refine ⟨ε,e,min_le_left _ _,?_⟩
  rw [show ((k:ℝ)+1)*(ε/δ)+L*ε=ε*a by unfold a; ring]
  exact top.trans_lt (half_lt_self Real.pi_pos)

end Stripes.Phase

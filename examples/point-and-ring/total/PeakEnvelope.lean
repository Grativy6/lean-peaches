import RadialMoments

/-! A signed combination can be bounded without summing the absolute
coefficients. First take the integral envelope of its squared speed. -/
noncomputable section
namespace RingLab.Band
open Real Set MeasureTheory Filter Mixture
open scoped Topology

variable {ι : Type*} [Fintype ι] (c a : ι → ℝ) {s t q : ℝ}

theorem decay (ha : ∀ i, 0<a i) (ht : 0≤t) :
    Tendsto (Mixture.speed (g c a (1/2) t)) atTop (𝓝 0) := by
  have z (i : ι) := positive (ha i) (by norm_num : (0:ℝ)<1/2) ht
  have h (i : ι) : Tendsto (fun x : ℝ => x / width (a i) (1/2) t) atTop atTop :=
    tendsto_id.atTop_div_const (z i)
  have f : Tendsto (g c a (1/2) t) atTop (𝓝 0) := by
    have b (i : ι) : Tendsto (ω (c i) (width (a i) (1/2) t)) atTop (𝓝 0) := by
      unfold ω
      simpa only [Function.comp_def,mul_zero,neg_div] using
        (tendsto_exp_neg_atTop_nhds_zero.comp (h i)).const_mul (c i / (width (a i) (1/2) t)^2)
    unfold g
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => b i)
  have d (i : ι) :
      Tendsto (fun x => x * ω (c i) (width (a i) (1/2) t) x) atTop (𝓝 0) := by
    let s := width (a i) (1/2) t
    have hs : 0<s := z i
    have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (h i)).const_mul (c i/s)
    rw [mul_zero] at e
    refine e.congr' (Eventually.of_forall fun x => ?_)
    change c i/s * ((x/s)^1 * exp (-(x/s)))=x*ω (c i) s x
    rw [ω,neg_div];ring
  have v := (tendsto_finsetSum Finset.univ (fun i _ => d i)).mul f
  simp only [Finset.sum_const_zero,zero_mul] at v
  refine v.congr' (Eventually.of_forall fun x => ?_)
  rw [Mixture.speed,sq,←mul_assoc,g,←Finset.mul_sum]

theorem spatial (ha : ∀ i, 0<a i) (ht : 0≤t) (hq : 0≤q) :
    Mixture.speed (g c a (1/2) t) q ≤
    ∫ y in Ioi (0:ℝ), y^2*(g₁ c a (1/2) t y)^2 := by
  let F := g c a (1/2) t
  let G := g₁ c a (1/2) t
  let b := fun y => y^2*(G y)^2
  let h := fun y => -(F y*F y+y*(2*F y*G y))
  have d (y : ℝ) : HasDerivAt (fun z => -Mixture.speed F z) (h y) y := by
    have g' : HasDerivAt F (G y) y := radial_first ..
    convert ((hasDerivAt_id' y).fun_mul (g'.fun_pow 2)).fun_neg using 1 <;>
      first | rfl | (unfold h;norm_num;ring)
  have fc : Continuous F := continuous_iff_continuousAt.mpr fun y => (radial_first c a _ _ y).continuousAt
  have gc : Continuous G := continuous_iff_continuousAt.mpr fun y => (radial_second c a _ _ y).continuousAt
  have hc : Continuous h := by unfold h;fun_prop
  have bc : Continuous b := by unfold b;fun_prop
  have cmp (y : ℝ) : h y ≤ b y := by
    unfold h b
    nlinarith [sq_nonneg (F y+y*G y)]
  have each {R : ℝ} (p : q≤R) :
      Mixture.speed F q-Mixture.speed F R ≤ ∫ y in Ioi (0:ℝ), b y := by
    have bound : (∫ y in q..R, h y) ≤ ∫ y in q..R, b y := intervalIntegral.integral_mono_on p (hc.intervalIntegrable _ _)
      (bc.intervalIntegrable _ _) (fun y _ => cmp y)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
      (hc.intervalIntegrable _ _),intervalIntegral.integral_of_le p] at bound
    have full : IntegrableOn b (Ioi (0:ℝ)) := (second_moment c a ha ht).1
    have nz : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] b :=
      Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have inside : Ioc q R ⊆ Ioi (0:ℝ) := fun y hy => hq.trans_lt hy.1
    apply le_trans _ (setIntegral_mono_set full nz inside.eventuallyLE)
    linarith
  have l : Tendsto (fun y => Mixture.speed F q - Mixture.speed F y) atTop
      (𝓝 (Mixture.speed F q)) := by
    simpa only [sub_zero] using tendsto_const_nhds (x:=Mixture.speed F q) |>.sub (decay c a ha ht)
  exact le_of_tendsto l ((eventually_ge_atTop q).mono fun _ h => each h)

end RingLab.Band

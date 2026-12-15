import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-! Recover the free quadratic trace from exact equalities of loaded charge.
The analytic and flat hypotheses come from the heat calculation. -/
noncomputable section
namespace RingLab.History
open Set Filter Topology

/-- Z is the charge difference, b is the common switching rate and P is
the loaded power difference before multiplication by that rate. -/
theorem power_zeros {Z b P : ℝ → ℝ} (zero : Z 0 = 0)
    (cont : ContinuousOn Z (Ici 0))
    (diff : ∀ t > 0, HasDerivAt Z (b t * P t) t)
    (pos : ∀ t > 0, 0 < b t)
    (zeros : ∃ᶠ t in 𝓝[>] (0:ℝ), Z t = 0) :
    ∃ᶠ t in 𝓝[>] (0:ℝ), P t = 0 := by
  intro no
  obtain ⟨d,hd,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp no
  obtain ⟨t,zt,ht⟩ := (zeros.and_eventually (Ioo_mem_nhdsGT hd)).exists
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_zero (f' := fun s => b s * P s)
    ht.1 (cont.mono Icc_subset_Ici_self) (zero.trans zt.symm) (fun s hs => diff s hs.1)
  have pc : P c ≠ 0 := sub (show c ∈ Ioo (0:ℝ) d from ⟨hc.1,hc.2.trans ht.2⟩)
  exact (mul_ne_zero (pos c hc.1).ne' pc) eq

/-- An analytic free response cannot have a first nonzero Taylor term if
the disturbed response vanishes arbitrarily close to the switch and the
disturbance is smaller than every power of time. -/
theorem flat_recovery {F P : ℝ → ℝ}
    (analytic : AnalyticOnNhd ℝ F (Ici 0))
    (flat : ∀ n : ℕ, Tendsto (fun t => (P t - F t)/t^n) (𝓝[>] (0:ℝ)) (𝓝 0))
    (zeros : ∃ᶠ t in 𝓝[>] (0:ℝ), P t = 0) :
    EqOn F 0 (Ici (0:ℝ)) := by
  have mem : (0:ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr le_rfl
  apply analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici mem
  by_contra bad
  obtain ⟨n,g,hg,nz,form⟩ :=
    (analytic 0 mem).exists_eventuallyEq_pow_smul_nonzero_iff.mpr bad
  have limit : Tendsto (fun t => P t/t^n) (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
    have u := (flat n).add (hg.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ)))
    rw [zero_add] at u
    apply u.congr'
    filter_upwards [form.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht pos
    have h : t ≠ 0 := (show 0 < t from pos).ne'
    simp only [sub_zero,smul_eq_mul] at ht
    rw [ht]
    field_simp
    ring
  obtain ⟨t,hz,hne⟩ := (zeros.and_eventually (limit.eventually_ne nz)).exists
  exact hne (by simp [hz])

/-- Allow the sample times to cluster at any positive active time, including
the end of the schedule if the active law is analytically extended. -/
theorem history {Z b P F : ℝ → ℝ}
    (zero : Z 0 = 0) (cont : ContinuousOn Z (Ici 0))
    (diff : ∀ t > 0, HasDerivAt Z (b t * P t) t)
    (pos : ∀ t > 0, 0 < b t)
    (active : AnalyticOnNhd ℝ Z (Ioi 0))
    (analytic : AnalyticOnNhd ℝ F (Ici 0))
    (flat : ∀ n : ℕ, Tendsto (fun t => (P t - F t)/t^n) (𝓝[>] (0:ℝ)) (𝓝 0))
    (samples : (∃ᶠ t in 𝓝[>] (0:ℝ), Z t = 0) ∨
      ∃ a > (0:ℝ), ∃ᶠ t in 𝓝[≠] a, Z t = 0) :
    EqOn F 0 (Ici (0:ℝ)) := by
  apply flat_recovery analytic flat
  apply power_zeros zero cont diff pos
  rcases samples with h|⟨a,ha,h⟩
  · exact h
  have eq := active.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Ioi ha h
  exact (eventually_mem_nhdsWithin.mono fun _ ht => eq ht).frequently

#print axioms power_zeros
#print axioms flat_recovery
#print axioms history
end RingLab.History

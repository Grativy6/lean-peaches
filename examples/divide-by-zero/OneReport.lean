import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- The real and imaginary coordinates are just the two reported probabilities.
   Only positive rescaling preserves an oriented direction. -/
noncomputable section
namespace OneReport
open NormedSpace Filter Topology

def cone (z : ℂ) : Prop := 0 ≤ z.im ∧ z.im ≤ z.re
def legal (z : ℂ) : Prop := cone z ∧ z.re ≤ 1
def conditional (z : ℂ) : Option ℝ :=
  if z.re = 0 then none else some (z.im / z.re)

theorem origin_only {z : ℂ} (h : legal z) (hx : z.re = 0) : z = 0 := by
  apply Complex.ext hx
  exact le_antisymm (h.1.2.trans hx.le) h.1.1

theorem undefined_at_zero : conditional 0 = none := by simp [conditional]

theorem straight_cast {t p : ℝ} (ht : 0<t) (ht' : t ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    legal ⟨t,t*p⟩ ∧ conditional ⟨t,t*p⟩ = some p := by
  refine ⟨⟨⟨mul_nonneg ht.le hp, ?_⟩, ht'⟩, ?_⟩
  · change t*p ≤ t
    exact mul_le_of_le_one_right ht.le hp'
  · simp [conditional, ht.ne']

theorem normalized_cone {z : ℂ} (h : cone z) : cone (NormedSpace.normalize z) := by
  have hn : 0 ≤ ‖z‖⁻¹ := by positivity
  simp only [cone, NormedSpace.normalize, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨mul_nonneg hn h.1, mul_le_mul_of_nonneg_left h.2 hn⟩

theorem legal_unit {z : ℂ} (h : cone z) (hz : ‖z‖ = 1) : legal z :=
  ⟨h, (Complex.re_le_norm z).trans hz.le⟩

theorem scaled_legal {z : ℂ} {t : ℝ} (h : legal z) (ht : 0 < t) (ht' : t ≤ 1) :
    legal (t • z) := by
  simp only [legal, cone, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨⟨mul_nonneg ht.le h.1.1, mul_le_mul_of_nonneg_left h.1.2 ht.le⟩,
    (mul_le_of_le_one_right ht.le h.2).trans ht'⟩

theorem unit_equation (z : ℂ) : ‖z‖ = 1 ↔ z.re^2 + z.im^2 = 1 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  constructor
  · intro h
    rw [h] at hs
    linarith
  · intro h
    nlinarith [norm_nonneg z]

def arrives (u : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), legal (f t) ∧ f t ≠ 0) ∧
    Tendsto (fun t => NormedSpace.normalize (f t)) (𝓝[>] 0) (𝓝 u)

theorem closed_arc : IsClosed {u : ℂ | ‖u‖ = 1 ∧ cone u} :=
  (isClosed_eq continuous_norm continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im Complex.continuous_re))

/-- Even allowing arbitrary curved approaches, precisely the arc
    from (1,0) up to (1,1)/sqrt(2) can occur as a limiting bearing. -/
theorem exact_arc (u : ℂ) : arrives u ↔ ‖u‖ = 1 ∧ cone u := by
  constructor
  · rintro ⟨f,_,hf,hu⟩
    apply closed_arc.mem_of_tendsto hu
    filter_upwards [hf] with t ht
    exact ⟨norm_normalize ht.2, normalized_cone ht.1.1⟩
  · rintro ⟨hn, h⟩
    refine ⟨fun t => t • u, ?_, ?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => t • u) :=
        continuous_id.smul continuous_const
      simpa using hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact ⟨scaled_legal (legal_unit h hn) ht.1 ht.2.le,
        smul_ne_zero ht.1.ne' (norm_ne_zero_iff.mp (by rw [hn]; norm_num))⟩
    · apply (tendsto_const_nhds (x:=u)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [normalize_smul_of_pos (show 0 < t from ht), normalize_eq_self_of_norm_eq_one hn]

/-- Two different cases collapse to the same endpoint. No assignment
    there can continuously extend the ordinary conditional on the cone. -/
theorem no_extension (g : ℂ → ℝ) (agree : ∀ z, legal z → 0 < z.re → g z = z.im/z.re) :
    ¬ ContinuousWithinAt g {z | legal z} 0 := by
  intro cont
  have forced (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : g 0 = p := by
    let f : ℝ → ℂ := fun t => t • (⟨1,p⟩:ℂ)
    have lin : Continuous f := continuous_id.smul continuous_const
    have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      simpa [f] using (lin.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
    have reg : ∀ᶠ t in 𝓝[>] (0:ℝ), legal (f t) ∧ g (f t) = p := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      have hft : f t = (⟨t,t*p⟩ : ℂ) := by apply Complex.ext <;> simp [f]
      rw [hft]
      have ok := (straight_cast ht.1 ht.2.le hp hp').1
      refine ⟨ok, ?_⟩
      rw [agree _ ok ht.1]
      exact (div_eq_iff ht.1.ne').mpr (mul_comm t p)
    have tf : Tendsto f (𝓝[>] 0) (𝓝[{z | legal z}] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf, reg.mono (fun _ h => h.1)⟩
    exact tendsto_nhds_unique (cont.tendsto.comp tf)
      ((tendsto_const_nhds (x:=p)).congr' (reg.mono (fun _ h => h.2.symm)))
  have h0 := forced 0 le_rfl zero_le_one
  have h1 := forced 1 zero_le_one le_rfl
  linarith

end OneReport

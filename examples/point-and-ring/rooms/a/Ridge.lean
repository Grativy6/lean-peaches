import Bracket

/-! A whole ridge and an exact radius have different evidentiary costs. -/
noncomputable section
namespace RingLab.Probe
open Real Set Filter Topology

/-- Continuity in angle at each fixed radius is sufficient. The
maximizer is unique and bracketed on every ray. -/
theorem closed_ridge {v : ℝ → Circle → ℝ} {ρ : Circle → ℝ}
    (shape : SinglePeak v ρ)
    (strict : ∀ z r, 0≤r → r≠ρ z → v r z < v (ρ z) z)
    (around : ∀ r, 0≤r → Continuous (v r))
    (band : ∀ z, 1<ρ z ∧ ρ z<3) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro z
  have pos : 0≤ρ z := by linarith [(band z).1]
  apply tendsto_order.mpr
  constructor
  · intro a low
    by_cases ha : 0≤a
    · have stays := (around a ha).continuousAt.eventually_lt
        (around (ρ z) pos).continuousAt (strict z a ha low.ne)
      exact stays.mono fun y better ↦ lt_of_not_ge fun fail ↦
        better.not_ge ((shape y a (ρ z) ha low.le).2 fail)
    exact Eventually.of_forall fun y ↦ by linarith [(band y).1]
  intro b high
  have hb : 0≤b := pos.trans high.le
  have stays := (around b hb).continuousAt.eventually_lt
    (around (ρ z) pos).continuousAt (strict z b hb high.ne')
  exact stays.mono fun y better ↦ lt_of_not_ge fun fail ↦
    better.not_ge ((shape y (ρ z) b pos high.le).1 fail)

/-- Any finite family of continuous measurements with positive
allowances is compatible with a nearby larger parameter. -/
theorem blur {I : Type*} [Finite I] {x : ℝ} {g : I → ℝ → ℝ} {e : I → ℝ}
    (good : ∀ i, ContinuousAt (g i) x) (pos : ∀ i, 0<e i) :
    ∃ y, x<y ∧ ∀ i, |g i x-g i y|<e i := by
  have all : ∀ᶠ y in 𝓝 x, ∀ i, |g i x-g i y|<e i := by
    apply eventually_all.mpr
    intro i
    have one := Metric.continuousAt_iff'.mp (good i) (e i) (pos i)
    exact one.mono (fun y h ↦ by rwa [← Real.dist_eq,dist_comm])
  have up : ∀ᶠ y in 𝓝[>] x, x<y := self_mem_nhdsWithin
  exact (up.and (all.filter_mono nhdsWithin_le_nhds)).exists

/-- Even keeping strength 1 and viscosity 1/2, every finite schedule
with positive error can miss a shift of the maximum at time three.
The observations may include other radii and other fixed times. -/
theorem same_finite {I : Type*} [Finite I] (r t e : I → ℝ)
    (clock : ∀ i, 0≤t i) (tol : ∀ i, 0<e i) :
    ∃ a : ℝ, 2<a ∧
      (∀ i, |r i * ω 1 (width 2 (1/2) (t i)) ((r i)^2) -
        r i * ω 1 (width a (1/2) (t i)) ((r i)^2)| < e i) ∧
      speedSq 1 (width a (1/2) 3) 4 <
        speedSq 1 (width a (1/2) 3) (width a (1/2) 3/2) := by
  let g := fun i a ↦ r i * ω 1 (width a (1/2) (t i)) ((r i)^2)
  have cont (i : I) : ContinuousAt (g i) 2 := by
    have h := RingLab.positive (a:=2) (ν:=1/2) (by norm_num) (by norm_num) (clock i)
    unfold g ω width
    unfold width at h
    fun_prop (disch := positivity)
  obtain ⟨a,ha,eq⟩ := blur cont tol
  exact ⟨a,ha,eq,RingLab.unique (by unfold width;linarith) (by norm_num) (by unfold width;linarith)⟩

#print axioms closed_ridge
#print axioms blur
#print axioms same_finite
end RingLab.Probe

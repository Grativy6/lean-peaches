import Rate

/-! Translation from a sharp interpolation inequality to a sharp
power threshold. The hypotheses isolate what must be checked for
each particular angular space and layout. -/
noncomputable section
namespace RingLab.Probe.Round
open Real

variable {X : Type} {N : ℕ} {p : Fin N → X} {e M U E h : ℝ}
  {F : Submodule ℝ (X → ℝ)}

structure Sharp (F : Submodule ℝ (X → ℝ)) (p : Fin N → X) (M : ℝ) : Prop where
  constants : (fun _ ↦ (1:ℝ)) ∈ F
  positive : 0<M
  bound : ∀ f ∈ F, ∀ d : ℝ, 0≤d → (∀ i, |f (p i)|≤d) → ∀ x, |f x|≤M*d
  attained : ∃ f ∈ F, (∀ i, |f (p i)|≤1) ∧ ∃ x, f x=M

def RulesOutStop (F : Submodule ℝ (X → ℝ)) (p : Fin N → X) (U e : ℝ) :=
  ∀ f ∈ F, ∀ g ∈ F, (∀ x, U≤f x) →
    ∀ y : Fin N → ℝ, (∀ i, |y i-f (p i)|≤e) → (∀ i, |y i-g (p i)|≤e) → ∀ x, 0<g x

theorem touches (sharp : Sharp F p M) (hu : 0<U) (low : U≤2*M*e) :
    ∃ g ∈ F, (∀ x, 0≤g x) ∧ (∃ x, g x=0) ∧
      ∃ y : Fin N → ℝ, (∀ i, |y i-U|≤e) ∧ ∀ i, |y i-g (p i)|≤e := by
  have hp := sharp.positive
  obtain ⟨w,mem,clip,x,high⟩ := sharp.attained
  let g := fun z ↦ U-(U/M)*w z
  have good : g ∈ F := by
    have c := F.smul_mem U sharp.constants
    have h := F.sub_mem c (F.smul_mem (U/M) mem)
    simpa [g,Pi.smul_def,Pi.sub_def] using h
  have gap (z) : 0≤g z := by
    have upper := (le_abs_self _).trans (sharp.bound w mem 1 (by norm_num) clip z)
    have v := mul_le_mul_of_nonneg_left upper (by positivity : 0≤U/M)
    rw [mul_one,div_mul_cancel₀ _ hp.ne'] at v
    exact sub_nonneg.mpr v
  have narrow (i) : |U-g (p i)|≤2*e := by
    rw [show U-g (p i)=(U/M)*w (p i) by unfold g;ring,abs_mul,abs_of_pos (by positivity : 0<U/M)]
    exact (mul_le_of_le_one_right (by positivity) (clip i)).trans
      ((div_le_iff₀ hp).mpr (by linarith))
  refine ⟨g,good,gap,⟨x,by unfold g;rw [high,div_mul_cancel₀ _ hp.ne',sub_self]⟩,
    fun i ↦ (U+g (p i))/2,?_,?_⟩ <;> intro i <;> rw [abs_le] <;>
    constructor <;> linarith [(abs_le.mp (narrow i)).1,(abs_le.mp (narrow i)).2]

theorem strict_test (sharp : Sharp F p M) (hu : 0<U) (tol : 0≤e) :
    RulesOutStop F p U e ↔ 2*M*e<U := by
  constructor
  · intro h
    by_contra! low
    obtain ⟨g,mg,_,⟨x,hx⟩,y,left,right⟩ := touches sharp hu low
    have base : (fun _ ↦ U) ∈ F := by simpa [Pi.smul_def] using F.smul_mem U sharp.constants
    exact (h _ base _ mg (fun _ ↦ le_rfl) y left right x).ne' hx
  intro high f mf g mg a y b c x
  have pair (i) : |(f-g) (p i)| ≤ 2*e := by
    rw [Pi.sub_apply,abs_le]
    obtain ⟨bl,br⟩ := abs_le.mp (b i)
    obtain ⟨cl,cr⟩ := abs_le.mp (c i)
    constructor <;> linarith
  have bound := (abs_le.mp (sharp.bound _ (F.sub_mem mf mg) _ (by positivity : 0≤2*e) pair x)).2
  rw [Pi.sub_apply] at bound
  linarith [a x]

theorem cost_of_sharp (sharp : Sharp F p M) (n : 0<N) (hu : 0<U) (hh : 0<h) (he : 0<E) :
    RulesOutStop F p U (h/√(E/N)) ↔ 4*N*M^2*h^2/U^2<E := by
  have hp := sharp.positive
  have hn : 0<(N:ℝ) := by exact_mod_cast n
  have p : 0<E/(N:ℝ) := by positivity
  rw [strict_test sharp hu (by positivity),←sq_lt_sq₀ (by positivity) hu.le,
    mul_pow,div_pow,sq_sqrt p.le]
  field_simp
  ring_nf

#print axioms touches
#print axioms strict_test
#print axioms cost_of_sharp
end RingLab.Probe.Round

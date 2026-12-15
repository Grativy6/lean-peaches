import SameEnergy

/-! The same energy can be written using dual Gaussian widths.
In these coordinates time multiplies every mode by the same factor,
so the energy contracts even for signed combinations. -/
noncomputable section
namespace RingLab.Mixture
open Real MeasureTheory Set Finset
variable {ι : Type} [Fintype ι] (c a : ι → ℝ) (t : ℝ)

def spectrum (q : ℝ) := ∑ i, c i * exp (-width (a i) (1/2) t*q)
def dual (s : ℝ) := 1/s

theorem dual_atom (C q : ℝ) {s : ℝ} (h : 0<s) :
    ω (C/s^2) (width (dual s) (1/2) 0) q = C*exp (-s*q) := by
  rw [show width (dual s) (1/2) 0=1/s by simp [width,dual],ω,
    show -q/(1/s)= -s*q by field_simp]
  field_simp

theorem spectral (ha : ∀ i, 0<a i) (ht : 0≤t) :
    IntegrableOn (fun r => π*r^3*(spectrum c a t (r^2))^2) (Ioi (0:ℝ)) ∧
    (∫ r in Ioi (0:ℝ), π*r^3*(spectrum c a t (r^2))^2) =
      energyAt (g c a (1/2)) t := by
  let s (i : ι) := width (a i) (1/2) t
  have hs (i : ι) : 0<s i := positive (ha i) (by norm_num) ht
  let C (i : ι) := c i / (s i)^2
  let A (i : ι) := dual (s i)
  have good (i : ι) : 0<A i := one_div_pos.mpr (hs i)
  let G := g C A (1/2)
  have hf : Realized G := ⟨ι,inferInstance,C,A,good,rfl⟩
  have eq : spectrum c a t = G 0 := by
    funext q
    unfold spectrum G g
    exact sum_congr rfl fun i _ => (dual_atom _ _ (hs i)).symm
  rw [eq]
  simp_rw [sq (G 0 _),←mul_assoc]
  refine ⟨integrable le_rfl hf hf,?_⟩
  change bill (G 0) = bill (g c a (1/2) t)
  rw [energy C A _ _ good (by norm_num) le_rfl,energy c a _ _ ha (by norm_num) ht]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h := hs i
  have k := hs j
  rw [show width (A i) (1/2) 0=1/s i by simp [width,A,dual],
      show width (A j) (1/2) 0=1/s j by simp [width,A,dual]]
  change π*C i*C j/(2*(1/s i+1/s j)^2) = π*c i*c j/(2*(s i+s j)^2)
  unfold C
  field_simp
  ring

theorem contraction {F : Flow} (f : Realized F) {t u : ℝ} (ht : 0≤t) (hu : t≤u) :
    energyAt F u ≤ energyAt F t := by
  obtain ⟨ι,fi,c,a,h,rfl⟩ := f
  have e (q : ℝ) : spectrum c a u q = exp (-2*(u-t)*q)*spectrum c a t q := by
    rw [spectrum,spectrum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm,←exp_add]
    congr 2
    unfold width;ring
  obtain ⟨lt,ct⟩ := spectral c a t h ht
  obtain ⟨lu,cu⟩ := spectral c a u h (ht.trans hu)
  rw [←cu,←ct]
  refine setIntegral_mono_on lu lt measurableSet_Ioi ?_
  intro r hr
  have rp : 0<r := hr
  rw [e,mul_pow]
  have k : exp (-2*(u-t)*r^2) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have m := pow_le_pow_left₀ (exp_pos _).le k 2
  rw [one_pow] at m
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_left (sq_nonneg _) m

theorem zero_slice {F : Flow} (f : Realized F) {t : ℝ} (ht : 0≤t)
    (zero : energyAt F t=0) {q : ℝ} (hq : 0<q) : F t q=0 := by
  let j (r : ℝ) := π*r^3*F t (r^2)*F t (r^2)
  have cont : Continuous (F t) := by
    obtain ⟨ι,fi,b,s,_,rfl⟩ := f
    exact continuous_iff_continuousAt.mpr fun y => (radial_first b s _ t y).continuousAt
  have cj : Continuous j := by unfold j;fun_prop
  have j0 : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have p : 0<r := hr
    change 0≤π*r^3*F t (r^2)*F t (r^2)
    rw [mul_assoc (π*r^3),←sq]
    positivity
  by_contra bad
  have yes : j (√q) ≠ 0 := by
    unfold j
    rw [sq_sqrt hq.le]
    exact mul_ne_zero (mul_ne_zero (by positivity) bad) bad
  have pos : 0 < energyAt F t := by
    apply (integral_pos_iff_support_of_nonneg_ae j0 (integrable ht f f)).mpr
    rw [Measure.restrict_apply cj.isOpen_support.measurableSet]
    exact (cj.isOpen_support.inter isOpen_Ioi).measure_pos volume
      ⟨√q,yes,sqrt_pos.mpr hq⟩
  exact pos.ne zero.symm

end RingLab.Mixture

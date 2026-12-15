import RadialMoments
import AlignedAxis

/-! Pressure at the origin relative to zero at infinity is minus the
squared angular-speed norm in the squared-radius coordinate. -/
noncomputable section
namespace RingLab.Gauge
open Real Set MeasureTheory Finset RingLab.Mixture

def innerP (F G : Flow) (s : ℝ) := (∫ q in Ioi (0:ℝ), F s q*G s q)/2
def well (F : Flow) (s : ℝ) := innerP F F s
def reading (s : ℝ) (F : World) := well F.val s

theorem atom {u v : ℝ} (hu : 0<u) (hv : 0<v) (C D : ℝ) :
    IntegrableOn (fun q => ω C u q*ω D v q) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), ω C u q*ω D v q) = C*D/(u*v*(u+v)) := by
  have p : 0 < 1/u+1/v := by positivity
  obtain ⟨int,e⟩ := Band.moment 0 p
  have same (q : ℝ) : ω C u q*ω D v q =
      (C/u^2*(D/v^2))*(q^0*exp (-((1/u+1/v)*q))) := by
    rw [show -((1/u+1/v)*q) = -q/u + -q/v by ring,exp_add,ω,ω]
    ring
  simp_rw [same]
  refine ⟨Integrable.const_mul int _,?_⟩
  rw [integral_const_mul,e]
  norm_num
  field_simp
  ring

theorem pairings {ι κ : Type} [Fintype ι] [Fintype κ] (C a : ι → ℝ) (D b : κ → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    IntegrableOn (fun q => g C a (1/2) s q * g D b (1/2) s q) (Ioi (0:ℝ)) ∧
    innerP (g C a (1/2)) (g D b (1/2)) s =
      (∑ i, ∑ j, C i*D j / (width (a i) (1/2) s * width (b j) (1/2) s *
        (width (a i) (1/2) s+width (b j) (1/2) s)))/2 := by
  let h (i : ι) (j : κ) (q : ℝ) :=
    ω (C i) (width (a i) (1/2) s) q * ω (D j) (width (b j) (1/2) s) q
  have atom' (i : ι) (j : κ) :=
    atom (positive (ha i) (by norm_num : (0:ℝ)<1/2) hs)
         (positive (hb j) (by norm_num : (0:ℝ)<1/2) hs) (C i) (D j)
  have row (i : ι) : IntegrableOn (fun q => ∑ j, h i j q) (Ioi (0:ℝ)) :=
    integrable_finsetSum _ (fun j _ => (atom' i j).1)
  have e (q : ℝ) : g C a (1/2) s q * g D b (1/2) s q = ∑ i, ∑ j, h i j q := by
    unfold g h; rw [sum_mul_sum]
  unfold innerP
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  rw [integral_finsetSum _ (fun i _ => row i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (atom' i j).1)]
  exact sum_congr rfl fun j _ => (atom' i j).2

theorem center {ι : Type} [Fintype ι] (C a : ι → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (ha : ∀ i, 0 < a i) :
    -P C a (1/2) s 0 0 = well (g C a (1/2)) s := by
  rw [well,(pairings C a C a hs ha ha).2,P,head,Finset.sum_div,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_div,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have p := positive (ha i) (by norm_num : (0:ℝ)<1/2) hs
  have r := positive (ha j) (by norm_num : (0:ℝ)<1/2) hs
  simp [pair,ω]
  field_simp

variable {F G : Flow} {s : ℝ}

theorem finite (hs : 0≤s) (f : Realized F) (g : Realized G) :
    IntegrableOn (fun q => F s q*G s q) (Ioi (0:ℝ)) := by
  obtain ⟨ι,fi,w,a,ha,rfl⟩ := f
  obtain ⟨κ,fj,v,b,hb,rfl⟩ := g
  exact (pairings w a v b hs ha hb).1

theorem quadratic (hs : 0≤s) (f : Realized F) (g : Realized G) (x : ℝ) :
    well (F + x • G) s =
      well F s + 2*x*innerP F G s + x^2*well G s := by
  have eq (q : ℝ) : (F+x • G) s q * (F+x • G) s q =
      F s q*F s q + (2*x)*(F s q*G s q) + x^2*(G s q*G s q) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  unfold well innerP
  simp_rw [eq]
  have ff := finite hs f f
  have fg := (finite hs f g).const_mul (2*x)
  have gg := (finite hs g g).const_mul (x^2)
  have both : IntegrableOn (fun q => F s q*F s q + 2*x*(F s q*G s q))
      (Ioi (0:ℝ)) := ff.add fg
  rw [integral_add both gg, integral_add ff fg,
      integral_const_mul,integral_const_mul]
  ring

theorem well_nonneg (F : Flow) (s : ℝ) : 0 ≤ well F s := by
  apply div_nonneg _ (by norm_num)
  apply setIntegral_nonneg measurableSet_Ioi
  intro q _
  exact mul_self_nonneg _

theorem zero (hs : 0≤s) (f : Realized F) (h : well F s = 0) :
    energyAt F s = 0 := by
  have cont : Continuous (F s) := by
    obtain ⟨ι,fi,w,a,_,rfl⟩ := f
    exact continuous_iff_continuousAt.mpr fun q => (radial_first w a _ _ q).continuousAt
  have pos (q : ℝ) (hq : 0<q) : F s q = 0 := by
    by_contra bad
    have p : 0 < ∫ x in Ioi (0:ℝ), F s x * F s x := by
      have ht : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => F s x*F s x :=
        Filter.Eventually.of_forall fun x => mul_self_nonneg _
      apply (integral_pos_iff_support_of_nonneg_ae ht (finite hs f f)).mpr
      have cc : Continuous (fun x => F s x*F s x) := cont.mul cont
      rw [Measure.restrict_apply cc.isOpen_support.measurableSet]
      exact (cc.isOpen_support.inter isOpen_Ioi).measure_pos volume
        ⟨q,mul_ne_zero bad bad,hq⟩
    unfold well innerP at h
    linarith
  unfold energyAt dot pairing
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have p : 0 < r := hr
  rw [pos _ (by positivity),mul_zero]

#print axioms center
#print axioms quadratic
#print axioms zero
end RingLab.Gauge

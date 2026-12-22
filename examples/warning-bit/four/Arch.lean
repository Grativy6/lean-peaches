import Base
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Four

private theorem nonreal (x : ℂ) (h : f x = 0) : conj x ≠ x := by
  intro e
  have hz := Complex.conj_eq_iff_re.mp e
  rw [← hz] at h
  unfold f at h
  have hr : x.re^4 - 2*x.re^3 + 11*x.re^2 + 14*x.re + 24 = 0 := by exact_mod_cast h
  nlinarith [sq_nonneg (x.re*(x.re-1)), sq_nonneg (10*x.re+7)]

private theorem pair_dvd (g : ℂ[X]) (h : g ∣ p.map (algebraMap ℤ ℂ))
    (he : g.map (conj : ℂ →+* ℂ) = g) (hg : g.Monic) (hd : g.natDegree ≠ 0) :
    ∃ z : ℂ, (X-C z)*(X-C (conj z)) ∣ g := by
  have a : g.degree ≠ 0 := by rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g a
  have hzc := hz.map (conj : ℂ →+* ℂ)
  rw [he] at hzc
  have nz : conj z ≠ z := by
    apply nonreal
    rw [← p_at, aeval_def, ← eval_map]
    exact dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hz) h)
  obtain ⟨q,fq⟩ := dvd_iff_isRoot.mpr hz
  rw [fq,IsRoot.def,eval_mul,eval_sub,eval_X,eval_C] at hzc
  exact ⟨z,by rw [fq]; exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr
    ((mul_eq_zero.mp hzc).resolve_left (sub_ne_zero.mpr nz)))⟩

def pairList (a b : ℂ) : I → ℂ := ![a,conj a,b,conj b]

theorem complex_split : ∃ a b, Split (pairList a b) := by
  let g := p.map (algebraMap ℤ ℂ)
  have mon : g.Monic := p_monic.map _
  have deg : g.natDegree = 4 := (p_monic.natDegree_map _).trans p_deg
  have e : g.map (conj : ℂ →+* ℂ) = g := by
    unfold g
    rw [Polynomial.map_map]
    congr 1
  obtain ⟨a,ha⟩ := pair_dvd g dvd_rfl e mon (by omega)
  obtain ⟨q,eq⟩ := ha
  let A := (X-C a)*(X-C (conj a))
  have Am : A.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  change g = A*q at eq
  rw [eq] at mon deg e
  have qm := Monic.of_mul_monic_left Am mon
  have ad : A.natDegree = 2 := by
    unfold A
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  rw [natDegree_mul Am.ne_zero qm.ne_zero,ad] at deg
  have fix : A.map (conj : ℂ →+* ℂ) = A := by simp [A,mul_comm]
  rw [Polynomial.map_mul,fix] at e
  have qe := mul_left_cancel₀ Am.ne_zero e
  obtain ⟨b,hb⟩ := pair_dvd q (by change q ∣ g;rw [eq];exact dvd_mul_left _ _) qe qm (by omega)
  have eb := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C b).mul (monic_X_sub_C (conj b))) qm hb
    (by rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero];simp;omega)
  refine ⟨a,b,?_⟩
  unfold Split
  rw [Fin.prod_univ_four]
  change g = _
  rw [eq,eb]
  simp [A,pairList,mul_assoc]

theorem conjugate_norm (g : Poly) (z : ℂ) : ‖aeval (conj z) g‖ = ‖aeval z g‖ := by
  have aux : (conj : ℂ →+* ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
    Subsingleton.elim _ _
  have h := g.hom_eval₂ (algebraMap ℤ ℂ) (conj : ℂ →+* ℂ) z
  rw [aux] at h
  rw [aeval_def,← h,Complex.norm_conj,aeval_def]

theorem arch_norm (g : Poly) (a b : ℂ) (h : Split (pairList a b)) :
    |(N g : ℝ)| = (‖aeval a g‖*‖aeval b g‖)^2 := by
  rw [← Complex.norm_intCast,prod_at _ h,Fin.prod_univ_four]
  change ‖aeval a g * aeval (conj a) g * aeval b g * aeval (conj b) g‖ = _
  simp only [norm_mul,conjugate_norm]
  ring

end Four

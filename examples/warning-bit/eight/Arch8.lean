import Base8
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Eight

private theorem nonreal (x : ℂ) (h : f x = 0) : conj x ≠ x := by
  intro e
  have hz := Complex.conj_eq_iff_re.mp e
  rw [← hz] at h
  unfold f at h
  have hr : x.re^8-20*x.re^7+210*x.re^6-1064*x.re^5+3969*x.re^4-4340*x.re^3+15980*x.re^2+25584*x.re+40320 = 0 := by exact_mod_cast h
  linarith [sq_nonneg (x.re^4-10*x.re^3), sq_nonneg (10*x.re^3-266/5*x.re^2),
    sq_nonneg (30*x.re^2-217/3*x.re),sq_nonneg (100*x.re+3198/25),
    sq_nonneg (x.re^3),sq_nonneg (x.re^2),sq_nonneg x.re]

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

def pairList (a b c d : ℂ) : I → ℂ := ![a,conj a,b,conj b,c,conj c,d,conj d]

theorem complex_split : ∃ a b c d, Split (pairList a b c d) := by
  let g := p.map (algebraMap ℤ ℂ)
  have mon : g.Monic := p_monic.map _
  have deg : g.natDegree = 8 := (p_monic.natDegree_map _).trans p_deg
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
  obtain ⟨u,eb⟩ := hb
  let B := (X-C b)*(X-C (conj b))
  have bm : B.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  change q = B*u at eb
  rw [eb] at qm deg qe
  have um := Monic.of_mul_monic_left bm qm
  have bd : B.natDegree = 2 := by
    unfold B
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  rw [natDegree_mul bm.ne_zero um.ne_zero,bd] at deg
  have fixed : B.map (conj : ℂ →+* ℂ) = B := by simp [B,mul_comm]
  rw [Polynomial.map_mul,fixed] at qe
  have ue := mul_left_cancel₀ bm.ne_zero qe
  have du : u ∣ g := by rw [eq,eb]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨c,hc⟩ := pair_dvd u du ue um (by omega)
  obtain ⟨v,ec⟩ := hc
  let R := (X-C c)*(X-C (conj c))
  have rm : R.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  change u = R*v at ec
  rw [ec] at um deg ue du
  have vm := Monic.of_mul_monic_left rm um
  have rd : R.natDegree = 2 := by
    unfold R
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  rw [natDegree_mul rm.ne_zero vm.ne_zero,rd] at deg
  have fx : R.map (conj : ℂ →+* ℂ) = R := by simp [R,mul_comm]
  rw [Polynomial.map_mul,fx] at ue
  obtain ⟨d,hd⟩ := pair_dvd v (dvd_trans (dvd_mul_left _ R) du)
    (mul_left_cancel₀ rm.ne_zero ue) vm (by omega)
  have ed := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C d).mul (monic_X_sub_C (conj d))) vm hd
    (by rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero];simp;omega)
  refine ⟨a,b,c,d,?_⟩
  unfold Split
  rw [Fin.prod_univ_eight]
  change g = _
  rw [eq,eb,ec,ed]
  simp [A,B,R,pairList,mul_assoc]

theorem conjugate_norm (g : Poly) (z : ℂ) : ‖aeval (conj z) g‖ = ‖aeval z g‖ := by
  have aux : (conj : ℂ →+* ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
    Subsingleton.elim _ _
  have h := g.hom_eval₂ (algebraMap ℤ ℂ) (conj : ℂ →+* ℂ) z
  rw [aux] at h
  rw [aeval_def,← h,Complex.norm_conj,aeval_def]

theorem arch_norm (g : Poly) (a b c d : ℂ) (h : Split (pairList a b c d)) :
    |(N g : ℝ)| = (‖aeval a g‖*‖aeval b g‖*‖aeval c g‖*‖aeval d g‖)^2 := by
  rw [← Complex.norm_intCast,prod_at _ h,Fin.prod_univ_eight]
  change ‖aeval a g * aeval (conj a) g * aeval b g * aeval (conj b) g * aeval c g * aeval (conj c) g * aeval d g * aeval (conj d) g‖ = _
  simp only [norm_mul,conjugate_norm]
  ring

end Eight

import Base12
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Twelve

private theorem nonreal (x : ℂ) (h : f x = 0) : conj x ≠ x := by
  intro e
  have hz := Complex.conj_eq_iff_re.mp e
  rw [← hz] at h
  unfold f at h
  let t := x.re
  have hr : t^12-54*t^11+1397*t^10-21450*t^9+218823*t^8-1508562*t^7+7374191*t^6-23551110*t^5+58206676*t^4-48306984*t^3+173699712*t^2+312888960*t+479001600 = 0 := by unfold t;exact_mod_cast h
  by_cases low : t < 0
  · have u : 0 ≤ -t := by linarith
    linarith only [hr, sq_nonneg (10000*t+312888960/20000),sq_nonneg t,sq_nonneg (t^2),
      sq_nonneg (t^3),sq_nonneg (t^4),sq_nonneg (t^5),sq_nonneg (t^6),
      pow_nonneg u 3,pow_nonneg u 5,pow_nonneg u 7,pow_nonneg u 9,pow_nonneg u 11]
  have tp : 0 ≤ t := by linarith
  by_cases hi : t ≤ 2
  · linarith only [hr,tp,pow_nonneg tp 12,mul_nonneg (show 0 ≤ 1397-54*t by linarith) (pow_nonneg tp 10),
      mul_nonneg (show 0≤218823-21450*t by linarith) (pow_nonneg tp 8),
      mul_nonneg (show 0≤7374191-1508562*t by linarith) (pow_nonneg tp 6),
      mul_nonneg (show 0≤58206676-23551110*t by linarith) (pow_nonneg tp 4),
      mul_nonneg (show 0≤173699712-48306984*t by linarith) (pow_nonneg tp 2)]
  have hp : 0 ≤ t-2 := by linarith
  linarith only [hr,sq_nonneg ((t-2)^6-15*(t-2)^5),sq_nonneg (15*(t-2)^5-121*(t-2)^4),
    sq_nonneg (70*(t-2)^4-14850/140*(t-2)^3),hp,pow_nonneg hp 2,pow_nonneg hp 3,
    pow_nonneg hp 4,pow_nonneg hp 5,pow_nonneg hp 6,pow_nonneg hp 8,pow_nonneg hp 10]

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

theorem prod_twelve {S : Type} [CommMonoid S] (g : I → S) :
    (∏ i, g i) = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 * g 9 * g 10 * g 11 := by
  unfold I at *
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one,mul_assoc]
  rfl

def pairList (a b c d e z : ℂ) : I → ℂ := ![a,conj a,b,conj b,c,conj c,d,conj d,e,conj e,z,conj z]

theorem complex_split : ∃ a b c d w z, Split (pairList a b c d w z) := by
  let g := p.map (algebraMap ℤ ℂ)
  have mon : g.Monic := p_monic.map _
  have deg : g.natDegree = 12 := (p_monic.natDegree_map _).trans p_deg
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
  obtain ⟨w,ed⟩ := hd
  let S := (X-C d)*(X-C (conj d))
  have sm : S.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  change v = S*w at ed
  have ve := mul_left_cancel₀ rm.ne_zero ue
  have dv : v ∣ g := dvd_trans (dvd_mul_left _ R) du
  rw [ed] at vm deg ve dv
  have wm := Monic.of_mul_monic_left sm vm
  have sd : S.natDegree = 2 := by
    unfold S
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  rw [natDegree_mul sm.ne_zero wm.ne_zero,sd] at deg
  have fs : S.map (conj : ℂ →+* ℂ) = S := by simp [S,mul_comm]
  rw [Polynomial.map_mul,fs] at ve
  obtain ⟨t,ht⟩ := pair_dvd w (dvd_trans (dvd_mul_left _ S) dv)
    (mul_left_cancel₀ sm.ne_zero ve) wm (by omega)
  obtain ⟨y,et⟩ := ht
  let T := (X-C t)*(X-C (conj t))
  have tm : T.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  change w = T*y at et
  have we := mul_left_cancel₀ sm.ne_zero ve
  have dw : w ∣ g := dvd_trans (dvd_mul_left _ S) dv
  rw [et] at wm deg we dw
  have ym := Monic.of_mul_monic_left tm wm
  have td : T.natDegree = 2 := by
    unfold T
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  rw [natDegree_mul tm.ne_zero ym.ne_zero,td] at deg
  have ft : T.map (conj : ℂ →+* ℂ) = T := by simp [T,mul_comm]
  rw [Polynomial.map_mul,ft] at we
  obtain ⟨z,hz⟩ := pair_dvd y (dvd_trans (dvd_mul_left _ T) dw)
    (mul_left_cancel₀ tm.ne_zero we) ym (by omega)
  have ez := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C z).mul (monic_X_sub_C (conj z))) ym hz
    (by rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero];simp;omega)
  refine ⟨a,b,c,d,t,z,?_⟩
  unfold Split
  rw [prod_twelve]
  change g = _
  rw [eq,eb,ec,ed,et,ez]
  simp [A,B,R,S,T,pairList,mul_assoc]
end Twelve

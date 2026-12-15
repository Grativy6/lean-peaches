import TwoMoments

/-! A double zero preserves all the readings and the derivative.
The two controls have independent effects on the two energy bills. -/
noncomputable section
namespace RingLab.Mixture
open Real Set MeasureTheory Polynomial
variable {F : Flow} {L : ℝ}

theorem outside_marks (S : Finset ℝ) : ∃ R : ℝ, 1 < R ∧ ∀ r>R,
    -4*r^2 ∉ S ∧ r^2 ∉ S := by
  let T := ∑ q ∈ S, |q|
  have t : 0 ≤ T := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have b {x : ℝ} (h : x∈S) : -T≤x ∧ x≤T :=
    abs_le.mp (Finset.single_le_sum (f:=fun q => |q|) (fun i _ => abs_nonneg i) h)
  refine ⟨2+T,by linarith,?_⟩
  intro r hr
  constructor
  · intro h
    nlinarith [(b h).1]
  intro h
  nlinarith [(b h).2]

theorem signs (S : Finset ℝ) (sol : Realized F) (a : ℝ)
    (pos : ∀ q<0, 0≤F 3 q ∧ (q∉S → 0<F 3 q))
    (other : ∀ q>0, 0≤a*F 3 q ∧ (q∉S → 0<a*F 3 q)) :
    0 < overlap F 0 ∧ 0 < a*overlap F 3 := by
  obtain ⟨R,hR,out⟩ := outside_marks S
  obtain ⟨integ,eq⟩ := initial_moment sol
  constructor
  · rw [←eq]
    apply positive_integral integ
    · intro r hr
      exact mul_nonneg (by positivity) (pos _ (by nlinarith)).1
    refine ⟨R,by linarith,?_⟩
    intro r hr
    have pr : 0<r := by linarith
    exact mul_pos (by positivity) ((pos _ (by nlinarith)).2 (out _ hr).1)
  unfold overlap dot pairing
  rw [←integral_const_mul]
  have base (r : ℝ) (hr : 0<r) : 0<π*r^3*classic 3 (r^2) := by
    unfold classic ω width; positivity
  apply positive_integral (Integrable.const_mul (integrable (by norm_num) realized_classic sol) a)
  · intro r hr
    rw [mul_left_comm]
    exact mul_nonneg (base r hr).le (other _ (by positivity)).1
  refine ⟨R,by linarith,?_⟩
  intro r hr
  have pr : 0<r := by linarith
  rw [mul_left_comm]
  exact mul_pos (base r pr) ((other _ (by positivity)).2 (out _ hr).2)

def pad (S : Finset ℝ) (L q : ℝ) := mark L q * (wall S L q)^2

theorem pair_controls (S : Finset ℝ) (large : 6*(2*S.card+2:ℝ)<L) :
    Achieved (pad S L) ∧ Achieved (fun q => mark L q*pad S L q) := by
  let p (x : ℝ) := X - C (mark L x)
  let P := ∏ x ∈ S, p x
  have d : P.natDegree ≤ S.card := (natDegree_prod_le S p).trans (by simp [p])
  have dd : ((P^2).natDegree:ℝ) ≤ 2*S.card := by
    rw [natDegree_pow]
    push_cast
    gcongr
  have de : ((X * P^2).natDegree:ℝ) ≤ 1 + 2*S.card := by
    have l : (X * P^2).natDegree ≤ (X:ℝ[X]).natDegree+(P^2).natDegree := natDegree_mul_le
    rw [natDegree_X] at l
    have r : ((X * P^2).natDegree:ℝ) ≤ 1 + ((P^2).natDegree:ℝ) := by exact_mod_cast l
    linarith
  have e (q : ℝ) : P.eval (mark L q) = wall S L q := by
    simp [P,p,eval_prod,wall]
  constructor
  · unfold pad
    simpa only [eval_pow,e] using polynomial (P^2) (by linarith : 6*((P^2).natDegree+1:ℝ) < L)
  have h := polynomial (X * P^2) (by linarith : 6*((X*P^2).natDegree+1:ℝ)<L)
  simpa only [eval_mul,eval_X,eval_pow,e,pad] using h

theorem pad_clear (S : Finset ℝ) (h : 0<L) (q : ℝ) (hq : q∉S) : 0 < pad S L q := by
  apply mul_pos (exp_pos _) (sq_pos_of_ne_zero _)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply sub_ne_zero.mpr
  intro e
  have k := (div_left_inj' h.ne').mp (exp_injective e)
  have qi : q=i := by linarith
  exact hq (qi.symm ▸ hi)

theorem pad_jet (S : Finset ℝ) (L : ℝ) (q : ℝ) (hq : q∈S) :
    pad S L q=0 ∧ HasDerivAt (pad S L) 0 q := by
  have z : wall S L q = 0 := Finset.prod_eq_zero hq (by exact sub_self _)
  have d : DifferentiableAt ℝ (wall S L) q := by unfold wall mark;fun_prop
  have c := (mark_deriv L q).fun_mul (d.hasDerivAt.fun_pow 2)
  simp [z] at c
  exact ⟨by simp [pad,z],c⟩

end RingLab.Mixture

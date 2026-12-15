import MixedEnergy
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Realize a polynomial times a Gaussian at the strictly positive
observation time t=3, with viscosity 1/2 and every initial width positive. -/
noncomputable section
namespace RingLab.Mixture
open Real Finset Polynomial
variable {F G : ℝ → ℝ} {L : ℝ}

/-- A radial angular-speed profile belonging to an actual flow at t=3. -/
def Achieved (F : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (fi : Fintype ι) (c a : ι → ℝ), (∀ i, 0<a i) ∧ F = @g ι fi c a (1/2) 3

theorem base : Achieved (ω 1 8) := by
  refine ⟨Unit,inferInstance,fun _ => 1, fun _ => 2,fun _ => by norm_num,?_⟩
  funext q
  norm_num [g,width]

theorem add (hf : Achieved F) (hg : Achieved G) : Achieved (fun x => F x + G x) := by
  classical
  obtain ⟨ι,fi,c,a,p,rfl⟩ := hf
  obtain ⟨κ,fj,b,s,q,rfl⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c b,Sum.elim a s,?_,?_⟩
  · rintro (i|j)
    · exact p i
    exact q j
  funext x
  simp [g,Fintype.sum_sum_type]

theorem scaled (hf : Achieved F) (m : ℝ) : Achieved (fun x => m*F x) := by
  obtain ⟨ι,fi,c,a,p,rfl⟩ := hf
  refine ⟨ι,fi,fun i => m*c i,a,p,?_⟩
  funext x
  rw [g,g,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold ω;ring

def mark (L q : ℝ) := exp (-q/L)

theorem polynomial (p : ℝ[X]) (size : 6*(p.natDegree+1:ℝ)<L) :
    Achieved (fun q => mark L q * p.eval (mark L q)) := by
  let n := p.natDegree+1
  let s (i : Fin n) := L/((i.val:ℝ)+1)
  have hL : 0<L := lt_trans (by positivity) size
  have h (i : Fin n) : 6<s i := by
    have v : (i.val:ℝ) ≤ p.natDegree := by
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact (lt_div_iff₀ (by positivity : 0<(i.val:ℝ)+1)).mpr (by linarith)
  refine ⟨Fin n,inferInstance,fun i => p.coeff i.val * (s i)^2,fun i => s i-6,
    fun i => sub_pos.mpr (h i),?_⟩
  funext q
  rw [eval_eq_sum_range,←Fin.sum_univ_eq_sum_range,mul_sum,g]
  apply sum_congr rfl
  intro i _
  have step : width (s i-6) (1/2) 3=s i := by unfold width;ring
  have pos : 0<s i := lt_trans (by norm_num) (h i)
  rw [step,ω, mul_div_cancel_right₀ _ (pow_pos pos 2).ne']
  have he : exp (-q/s i) = (mark L q)^(i.val+1) := by
    rw [mark,←exp_nat_mul]
    congr 1
    unfold s
    push_cast
    field_simp
  rw [he,pow_succ]
  ring

def wall (S : Finset ℝ) (L q : ℝ) := ∏ x ∈ S, (mark L q - mark L x)

theorem interpolate (S : Finset ℝ) (large : 6*(S.card+1:ℝ)<L) :
    Achieved (fun q => mark L q * wall S L q) := by
  let p (x : ℝ) := X - C (mark L x)
  have d : (∏ x ∈ S, p x).natDegree ≤ S.card := by
    exact (natDegree_prod_le S p).trans (by simp [p])
  have eq : (fun q => mark L q * wall S L q) =
      (fun q => mark L q * (∏ x ∈ S, p x).eval (mark L q)) := by
    funext q
    simp [wall,eval_prod,p]
  rw [eq]
  have dd : ((∏ x ∈ S, p x).natDegree:ℝ) ≤ S.card := by exact_mod_cast d
  exact polynomial _ (by linarith)

end RingLab.Mixture

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/- A low-degree polynomial cannot have too many separated small values.
   Among k+1 nodes choose one whose interpolation denominator has least
   norm. Every Lagrange weight stays integral throughout that node's
   closed ball up to and including its nearest neighbour. -/
noncomputable section
namespace Window.Cover
open Finset Polynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]

def distances (s : Finset ι) (v : ι → ℚ_[p]) (i : ι) (z : ℚ_[p]) : ℝ :=
  ∏ j ∈ s.erase i, ‖z - v j‖

private theorem closer (s : Finset ι) (v : ι → ℚ_[p]) (a z : ℚ_[p])
    (near : ∀ j ∈ s, ‖z-a‖ ≤ ‖a-v j‖) :
    (∏ j ∈ s, ‖z-v j‖) ≤ ∏ j ∈ s, ‖a-v j‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : ‖z-v i‖ ≤ ‖a-v i‖ := calc
      _ = ‖(z-a)+(a-v i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (Padic.nonarchimedean _ _).trans (max_le (near i (mem_insert_self _ _)) le_rfl)
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul h (ih (fun j hj => near j (mem_insert_of_mem hj)))
      (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

theorem numerator_bound (s : Finset ι) (v : ι → ℚ_[p]) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) (z : ℚ_[p])
    (near : ∀ l ∈ s.erase i, ‖z-v i‖ ≤ ‖v i-v l‖) :
    distances s v j z ≤ distances s v i (v i) := by
  by_cases e : i=j
  · subst j
    exact closer _ _ _ _ near
  have a : i ∈ s.erase j := mem_erase.mpr ⟨e,hi⟩
  have b : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm e,hj⟩
  unfold distances
  rw [← mul_prod_erase _ _ a, ← mul_prod_erase _ _ b, erase_right_comm (a:=j) (b:=i)]
  exact mul_le_mul (near j b) (closer _ _ _ _ fun l hl => near l (mem_of_mem_erase hl))
    (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

theorem integral_basis (s : Finset ι) (v : ι → ℚ_[p]) (inj : Set.InjOn v s)
    {i : ι} (hi : i ∈ s) (light : ∀ j ∈ s, distances s v i (v i) ≤ distances s v j (v j))
    (z : ℚ_[p]) (near : ∀ l ∈ s.erase i, ‖z-v i‖ ≤ ‖v i-v l‖)
    {j : ι} (hj : j ∈ s) : ‖(Lagrange.basis s v j).eval z‖ ≤ 1 := by
  have pos : 0 < distances s v j (v j) := by
    apply Finset.prod_pos
    intro l hl
    rw [norm_pos_iff,sub_ne_zero]
    exact fun eq => (mem_erase.mp hl).1 (inj (mem_of_mem_erase hl) hj eq.symm)
  have h := (numerator_bound _ _ hi hj z near).trans (light j hj)
  rw [Lagrange.basis,eval_prod,norm_prod]
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,norm_mul,norm_inv]
  rw [prod_mul_distrib,prod_inv_distrib]
  change (distances s v j (v j))⁻¹ * distances s v j z ≤ 1
  exact (inv_mul_le_iff₀ pos).mpr (by rwa [mul_one])

theorem small_sum (s : Finset ι) (w : ι → ℚ_[p]) {B : ℝ} (pos : 0 ≤ B)
    (h : ∀ j ∈ s, ‖w j‖ ≤ B) : ‖∑ j ∈ s, w j‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using pos
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj))))

theorem filled_ball (s : Finset ι) (v : ι → ℚ_[p]) (inj : Set.InjOn v s)
    (F : ℚ_[p][X]) (few : F.natDegree < s.card) {B : ℝ} (pos : 0 ≤ B)
    (h : ∀ j ∈ s, ‖F.eval (v j)‖ ≤ B) :
    ∃ i ∈ s, ∀ z : ℚ_[p], (∀ l ∈ s.erase i, ‖z-v i‖ ≤ ‖v i-v l‖) → ‖F.eval z‖ ≤ B := by
  obtain ⟨i,hi,light⟩ := exists_min_image s (fun j => distances s v j (v j))
    (card_pos.mp (by omega))
  refine ⟨i,hi,?_⟩
  intro z near
  have e := Lagrange.eq_interpolate (f:=F) inj
    (degree_le_natDegree.trans_lt (by exact_mod_cast few))
  rw [e,Lagrange.interpolate_apply,eval_finsetSum]
  apply small_sum _ _ pos
  intro j hj
  rw [eval_mul,eval_C,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (integral_basis s v inj hi light z near hj)).trans (h j hj)

end Window.Cover

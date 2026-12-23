import Interpolation
noncomputable section
namespace Window.Narrow
open Window.Cover Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]

theorem distance_pos (s : Finset ι) (v : ι → ℚ_[p]) (inj : Set.InjOn v s)
    {j : ι} (hj : j∈s) : 0 < distances s v j (v j) := by
  apply prod_pos
  intro l hl
  rw [norm_pos_iff,sub_ne_zero]
  exact fun e => (mem_erase.mp hl).1 (inj (mem_of_mem_erase hl) hj e.symm)

-- Each sample gets its own norm budget. Choose by the ratio of that
-- budget to the size of its Lagrange denominator.
theorem weighted_term (s : Finset ι) (v : ι → ℚ_[p]) (inj : Set.InjOn v s)
    (F : ℚ_[p][X]) {i j : ι} (hi : i∈s) (hj : j∈s)
    (price : ‖F.eval (v j)‖ / distances s v j (v j) ≤ ‖F.eval (v i)‖ / distances s v i (v i))
    (z : ℚ_[p]) (near : ∀ l∈s.erase i, ‖z-v i‖ ≤ ‖v i-v l‖) :
    ‖F.eval (v j)‖ * ‖(Lagrange.basis s v j).eval z‖ ≤ ‖F.eval (v i)‖ := by
  have pos := distance_pos s v inj hi
  have a := numerator_bound s v hi hj z near
  rw [Lagrange.basis,eval_prod,norm_prod]
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,norm_mul,norm_inv]
  rw [prod_mul_distrib,prod_inv_distrib]
  change ‖F.eval (v j)‖ * ((distances s v j (v j))⁻¹ * distances s v j z) ≤ _
  rw [←mul_assoc,←div_eq_mul_inv]
  exact (mul_le_mul price a (by unfold distances;positivity) (by positivity)).trans_eq
    (div_mul_cancel₀ _ pos.ne')

theorem flat_sample (s : Finset ι) (v : ι → ℚ_[p]) (inj : Set.InjOn v s)
    (F : ℚ_[p][X]) (few : F.natDegree<s.card) :
    ∃ i∈s, ∀ z : ℚ_[p], (∀ l∈s.erase i, ‖z-v i‖ ≤ ‖v i-v l‖) →
      ‖F.eval z‖ ≤ ‖F.eval (v i)‖ := by
  obtain ⟨i,hi,mx⟩ := exists_max_image s
    (fun j => ‖F.eval (v j)‖ / distances s v j (v j)) (card_pos.mp (by omega))
  refine ⟨i,hi,?_⟩
  intro z near
  have e := Lagrange.eq_interpolate (f:=F) inj
    (degree_le_natDegree.trans_lt (by exact_mod_cast few))
  conv_lhs => rw [e,Lagrange.interpolate_apply,eval_finsetSum]
  apply small_sum _ _ (norm_nonneg _)
  intro j hj
  rw [eval_mul,eval_C,norm_mul]
  exact weighted_term s v inj F hi hj (mx _ hj) z near

-- Different disks may have different depths, and their smaller samples
-- need not have a common valuation. Only separation of disks matters.
theorem mixed_bound (s : Finset ι) (v w : ι → ℚ_[p]) (inj : Set.InjOn v s)
    (F : ℚ_[p][X]) (inside : ∀ i∈s, ∀ l∈s.erase i, ‖w i-v i‖ ≤ ‖v i-v l‖)
    (change : ∀ i∈s, ‖F.eval (v i)‖ < ‖F.eval (w i)‖) :
    s.card ≤ F.natDegree := by
  by_contra! many
  obtain ⟨i,hi,e⟩ := flat_sample s v inj F many
  exact (change i hi).not_ge (e _ (inside i hi))

end Window.Narrow

import VariableCover
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {d : ℕ → ℕ} {F : R[X]}

theorem roots_monic (s : Finset ℕ) : (rootsAt s).Monic :=
  monic_prod_X_sub_C _ s

theorem roots_degree (s : Finset ℕ) : (rootsAt s).natDegree = s.card :=
  natDegree_finsetProd_X_sub_C_eq_card _ _

theorem vanishes {i : ℕ} (hi : i ∈ s) : (rootsAt s).eval (i:R)=0 := by
  rw [rootsAt,eval_prod]
  exact prod_eq_zero hi (by simp)

theorem product_at (s : Finset ℕ) (x : R) :
    (rootsAt s).eval x=∏ j ∈ s, (x-(j:R)) := by
  simp only [rootsAt,eval_prod,eval_sub,eval_C,eval_X]

theorem remove_one {i : ℕ} (hi : i∈s) (x : R) :
    (rootsAt s).eval x=(x-i)*(withoutNode s i).eval x := by
  rw [rootsAt,←Finset.mul_prod_erase _ _ hi,eval_mul,eval_sub,eval_X,eval_C,withoutNode]

theorem adjustment_low (s : Finset ℕ) (pos : s.Nonempty) (w : ℕ → R) :
    (adjust s w).natDegree < s.card := by
  have low : (adjust s w).natDegree ≤ s.card-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    unfold withoutNode
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi,le_refl]
  have := card_pos.mpr pos
  omega

theorem formula (mono : F.Monic) (deg : F.natDegree=s.card)
    (pos : s.Nonempty) (paid : Funded F s d) :
    ∃ w : ℕ → R, (∀ i∈s, (2:R)^(d i)∣w i) ∧ F=rootsAt s+adjust s w := by
  have V (i : ℕ) (hi : i∈s) : (2:R)^(d i)*differences s i∣F.eval (i:R) := by
    apply dvd_trans _ (paid i hi)
    rw [add_comm,pow_add]
    exact mul_dvd_mul_left _ (rent_exact s i).2
  choose! c C' using V
  let w := fun i => (2:R)^(d i)*c i
  refine ⟨w,fun i _ => dvd_mul_right _ _,?_⟩
  have hd : F.degree = (rootsAt s).degree := by
    rw [degree_eq_natDegree mono.ne_zero,degree_eq_natDegree (roots_monic _).ne_zero,
        deg,roots_degree]
  rw [add_comm,←sub_eq_iff_eq_add]
  have inj : Set.InjOn (fun n : ℕ => (n:R)) s := Nat.cast_injective.injOn
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s inj
  · have e := degree_sub_lt_left hd mono.ne_zero
        (show F.leadingCoeff=(rootsAt s).leadingCoeff from mono.trans (roots_monic s).symm)
    rwa [degree_eq_natDegree mono.ne_zero,deg] at e
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast adjustment_low s pos w)
  intro i hi
  rw [eval_sub,vanishes hi,sub_zero,adjust,eval_finsetSum,sum_eq_single_of_mem i hi,
      eval_mul,eval_C,eval_eq,C' i hi]
  · unfold w;ring
  · intro j _ ne;rw [eval_mul,eval_ne hi ne,mul_zero]

end Window.Addresses

import MissingPair
noncomputable section
namespace Window.Roots
open Window.Settling Polynomial Finset
open scoped Classical

-- This cubic is a control outside the binomial family.
def examplePoly : D[X] := X^3 + (C (-3)*X+1)

theorem cubic_degree : examplePoly.natDegree=3 ∧ examplePoly.Monic := by
  have h : (C (-3:D)*X+1).natDegree< (X^3 : D[X]).natDegree := by
    apply lt_of_le_of_lt (natDegree_add_le _ _) _
    have u := natDegree_C_mul_le (-3:D) X
    rw [natDegree_X] at u
    rw [natDegree_X_pow,natDegree_one]
    omega
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow _),
    (monic_X_pow 3).add_of_left (degree_lt_degree h)⟩

theorem cubic_disc : examplePoly.discr = (9:D)^2 := by
  have hd : examplePoly.degree=3 := by
    have e := (degree_eq_iff_natDegree_eq_of_pos (by decide : 0<3)).mpr cubic_degree.1
    exact_mod_cast e
  rw [discr_of_degree_eq_three hd,examplePoly]
  norm_num [coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_one]

theorem no_binary_root (x : D) : ¬ examplePoly.IsRoot x := by
  intro h
  have u := congrArg (view 1) (show examplePoly.eval x=0 from h)
  rw [examplePoly,eval_add,eval_pow,eval_X,eval_add,eval_mul,eval_C,eval_X,eval_one,
    map_add,map_pow,map_add,map_mul,map_neg,map_ofNat,map_one,map_zero] at u
  have bad : ∀ v : ZMod (2^1), v^3+(-3*v+1)≠0 := by decide +kernel
  exact bad _ u

theorem square_control :
    examplePoly.Monic ∧ examplePoly.natDegree=3 ∧ Simple examplePoly ∧
    IsSquare examplePoly.discr ∧ examplePoly.discr≠0 ∧ count examplePoly=0 := by
  refine ⟨cubic_degree.2,cubic_degree.1,fun x r => (no_binary_root x r).elim,?_,?_,?_⟩
  · rw [cubic_disc]
    exact IsSquare.sq _
  · rw [cubic_disc]
    norm_num
  · have e : examplePoly.roots.toFinset=∅ := by
      ext x
      simp only [Multiset.mem_toFinset,mem_roots cubic_degree.2.ne_zero,notMem_empty,
        iff_false]
      exact no_binary_root _
    rw [count,e,card_empty]

end Window.Roots

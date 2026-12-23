import QuadraticTest
noncomputable section
namespace Window.Roots
open Window.Settling Window.Slots Window.Warning Polynomial Finset
open scoped Classical

def Simple (P : D[X]) := ∀ x, P.IsRoot x → P.derivative.eval x ≠ 0

def count (P : D[X]) := P.roots.toFinset.card

theorem count_le (P : D[X]) : count P ≤ P.natDegree :=
  (Multiset.toFinset_card_le _).trans P.card_roots'

theorem count_step (x : D) (Q : D[X]) (m : Q.Monic)
    (simple : Simple ((X-C x)*Q)) :
    Q.eval x≠0 ∧ Simple Q ∧ count ((X-C x)*Q)=count Q+1 := by
  have nz := simple x (by simp [IsRoot])
  rw [derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,
      eval_C,sub_self,zero_mul,add_zero] at nz
  refine ⟨nz,?_,?_⟩
  · intro r hr e
    apply simple r (by rw [IsRoot,eval_mul,show Q.eval r=0 from hr,mul_zero])
    rw [derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,e,mul_zero,
      add_zero]
    exact hr
  · have away : x ∉ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset,mem_roots m.ne_zero]
      exact nz
    rw [count,count,roots_mul ((monic_X_sub_C x).mul m).ne_zero,roots_X_sub_C,
      Multiset.toFinset_add,Multiset.toFinset_singleton,Finset.singleton_union,card_insert_of_notMem away]

theorem residual {P : D[X]} (m : P.Monic) (simple : Simple P) :
    ∃ Q : D[X], Q.Monic ∧ (∀ x, ¬ Q.IsRoot x) ∧
      P.natDegree = count P + Q.natDegree ∧
      (IsSquare P.discr ↔ IsSquare Q.discr) := by
  induction P using WellFounded.induction (measure (fun p : D[X] => p.natDegree)).wf with
  | h P ih =>
    by_cases ex : ∃ x, P.IsRoot x
    · obtain ⟨x,r⟩ := ex
      obtain ⟨Q,e⟩ := dvd_iff_isRoot.mpr r
      have mon := (monic_X_sub_C x).of_mul_monic_left (e ▸ m)
      have d : P.natDegree = 1+Q.natDegree := by
        rw [e,(monic_X_sub_C x).natDegree_mul mon,natDegree_X_sub_C]
      obtain ⟨nz,good,card⟩ := count_step x Q mon (e ▸ simple)
      rw [←e] at card
      obtain ⟨T,tm,none,size,par⟩ := ih Q (by change Q.natDegree<P.natDegree;omega) mon good
      refine ⟨T,tm,none,by omega,Iff.trans ?_ par⟩
      by_cases pos : 0<Q.natDegree
      · rw [e,push_root x mon pos,remove_sq nz]
      · have one : P.degree=1 := by
          rw [←Nat.cast_one,degree_eq_iff_natDegree_eq_of_pos one_pos]
          omega
        have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (by omega : Q.natDegree≤0))
        rw [discr_of_degree_eq_one one,eq,discr_C]
    · refine ⟨P,m,fun x r => ex ⟨x,r⟩,?_,Iff.rfl⟩
      have empty : P.roots.toFinset=∅ := by
        ext x
        simp [mem_roots m.ne_zero,show ¬P.eval x = 0 from fun r => ex ⟨_,r⟩]
      rw [count,empty,card_empty,zero_add]

theorem defect {P : D[X]} (m : P.Monic) (simple : Simple P) :
    (count P=P.natDegree ∧ IsSquare P.discr) ∨
    (count P+2=P.natDegree ∧ ¬ IsSquare P.discr) ∨
    count P+3 ≤ P.natDegree := by
  obtain ⟨Q,mq,none,size,par⟩ := residual m simple
  by_cases empty : Q.natDegree=0
  · refine Or.inl ⟨by omega,par.mpr ?_⟩
    rw [eq_C_of_natDegree_eq_zero empty,discr_C]
    exact IsSquare.one
  right
  by_cases one : Q.natDegree=1
  · obtain ⟨z,e⟩ := linear mq one
    exact (none z e).elim
  by_cases two : Q.natDegree=2
  · refine Or.inl ⟨by omega,?_⟩
    intro sqD
    obtain ⟨z,e⟩ := quadratic mq two (par.mp sqD)
    exact none z e
  exact Or.inr (by omega)

end Window.Roots

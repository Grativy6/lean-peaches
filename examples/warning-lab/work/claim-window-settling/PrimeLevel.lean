import Deadline
import Mathlib.FieldTheory.Finite.Basic

/- At a prime allowance, reduction modulo the allowance loses all
   dependence on the integer target. All p linear factors are distinct. -/
noncomputable section
namespace Window.Settling
open Window.Census Window.Cover Polynomial Finset

theorem mod_falling (p k : ℕ) :
    (falling k).map (Int.castRingHom (ZMod p)) =
      ∏ j ∈ range k, (X-C (j:ZMod p)) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,Polynomial.map_mul,ih,Polynomial.map_sub,map_X,map_C,prod_range_succ,mul_comm]
    simp

theorem reduce_p (p : ℕ) (hp : 0<p) :
    (cleared p).map (Int.castRingHom (ZMod p)) =
      ∏ j ∈ range p, (X-C (j:ZMod p)) := by
  rw [←mod_falling]
  have h : cleared p = C (p:ℤ)*cleared (p-1)+falling p := by
    cases p with
    | zero => omega
    | succ p => rw [cleared,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [h,Polynomial.map_add,Polynomial.map_mul,map_C]
  simp

theorem reduce_level (p y : ℕ) (hp : 0<p) :
    (level p y).map (Int.castRingHom (ZMod p)) =
      ∏ j ∈ range p, (X-C (j:ZMod p)) := by
  have z : (p.factorial:ZMod p) = 0 := by
    obtain ⟨a,e⟩ := Nat.dvd_factorial hp le_rfl
    rw [e,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  rw [level,Polynomial.map_sub,reduce_p p hp,map_C]
  simp [z]

theorem distinct_product (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ∈ range p) :
    eval (i:ZMod p) (derivative (∏ j ∈ range p, (X-C (j:ZMod p)))) ≠ 0 := by
  rw [←Finset.mul_prod_erase _ _ hi,derivative_mul,derivative_X_sub_C,one_mul,eval_add,
    eval_mul (p:=X-C _),eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C,sub_ne_zero,ne_eq,ZMod.natCast_eq_natCast_iff]
  exact fun eq => (mem_erase.mp hj).1 (eq.eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp (mem_of_mem_erase hj))).symm

theorem prime_test (p y : ℕ) (hp : p.Prime) : testNumber p y ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let g := (cleared p).derivative.map φ
  have d : g.natDegree ≤ p-1 :=
    natDegree_map_le.trans (by rw [natDegree_derivative,(cleared_degree p).2])
  have degree : (∏ j ∈ range p, (X-C (j:ZMod p))).natDegree = p := by
    rw [←reduce_level p y hp.pos,(level_degree _ _ hp.pos).1.natDegree_map,
      (level_degree _ _ hp.pos).2]
  have ne : φ (testNumber p y) ≠ 0 := by
    rw [testNumber,←resultant_map_map]
    change ((level p y).map (Int.castRingHom (ZMod p))).resultant g p (p-1) ≠ 0
    rw [reduce_level p y hp.pos]
    have h := resultant_prod_left (range p) (fun j => X-C (j:ZMod p)) g _
      (Finset.prod_ne_zero_iff.mpr fun j _ => by rw [(monic_X_sub_C _).leadingCoeff];exact one_ne_zero) d
    rw [degree] at h
    rw [h]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ d]
    unfold g φ
    rw [←derivative_map,reduce_p p hp.pos]
    exact distinct_product p i hi
  exact fun zero => ne (by rw [zero,map_zero])

theorem prime_constant (p y : ℕ) (hp : p.Prime) : Fixed p (fun _ => y) :=
  fixed_constant hp.pos (prime_test p y hp)

theorem prime_settled (p : ℕ) (hp : p.Prime) : ∃ J c, Settled p J c :=
  settled_of_test hp.pos (prime_test p 0 hp)

end Window.Settling

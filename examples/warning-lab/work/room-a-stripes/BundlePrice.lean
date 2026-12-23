import BundleDigits

noncomputable section
namespace Stripes.Bundle
open Polynomial

variable {a i d q c v k : ℕ}

theorem read_eval (k z i : ℕ) :
    (read k z i).1=(segment k i).eval (z:ℤ) ∧
    (read k z i).2.1=(base i).eval (z:ℤ) ∧ (read k z i).2.2=k.choose i := by
  induction i with
  | zero => simp [segment,base,read]
  | succ i ih =>
    obtain ⟨P,Q,num⟩ := ih
    have step : k.choose i*(k-i)/(i+1)=k.choose (i+1) := by
      rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
    simp only [read,P,Q,num,step,segment_next,base_next,eval_add,eval_mul,pole,eval_C,
      eval_sub,eval_X,Nat.cast_succ,w,and_self]

theorem eval_disk (k a d B c : ℕ) : (read k (a+2^d*B) c).1 =
    (onDisk a d (segment k c)).eval (B:ℤ) := by
  rw [(read_eval _ _ _).1,onDisk,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C]
  push_cast
  rfl

theorem eval_word (k x c : ℕ) : (read k x c).1=(low k x 0 c).a := by
  rw [(read_eval _ _ _).1,link,first,Tree.constant]

theorem pole_charge (small : a<2^d) (bound : i<a+2^d) (q : ℕ) :
    OrderTwo (cost a d i+(if i=a then q else 0)) ((a:ℤ)+2^d*2^q-i) := by
  by_cases same : i=a
  · subst i
    have eq : cost a d a=d :=
      le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest
        (P:=fun t => (2:ℤ)^t ∣ (a:ℤ)-a) le_rfl (by simp))
    rw [eq,ite_eq_left rfl,add_sub_cancel_left,← pow_add]
    exact OrderTwo.pow _
  obtain ⟨n,price⟩ := OrderTwo.exists_of_ne (show (a:ℤ)-i≠0 by omega)
  have narrow : n < d := by
    have pay := Int.natAbs_dvd_natAbs.mpr price.lower
    rw [Int.natAbs_pow] at pay
    have le : 2^n ≤ ((a:ℤ)-i).natAbs := Nat.le_of_dvd
      (Int.natAbs_pos.mpr price.ne_zero) pay
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have eq : cost a d i=n := by
    apply le_antisymm
    · exact price.le (Nat.findGreatest_spec (P:=fun t => (2:ℤ)^t ∣ (a:ℤ)-i)
        (Nat.zero_le _) (by simp))
    exact Nat.le_findGreatest narrow.le price.lower
  rw [eq,ite_eq_right same,Nat.add_zero,add_sub_right_comm]
  exact price.add (dvd_mul_of_dvd_left (pow_dvd_pow _ narrow) _)

/-- The tag matching the center has an extra q powers of two in the
    packed product. Every other factor pays exactly its disk cost. -/
theorem base_charge (small : a<2^d) (bound : c<a+2^d) (q : ℕ) :
    OrderTwo (totalCost a d c+(if a≤c then q else 0))
      ((base c).eval ((a:ℤ)+2^d*2^q)) := by
  induction c with
  | zero =>
    rw [totalCost,base,eval_X]
    simpa [eq_comm] using pole_charge small bound q
  | succ c ih =>
    have pay := (pole_charge small bound q).mul (ih (by omega))
    rw [base_next,eval_mul,pole,eval_sub,eval_X,eval_C,totalCost]
    convert pay using 1
    split_ifs <;> omega

theorem total_price (small : a<2^d) (bound : c<a+2^d)
    (paid : (2:ℤ)^(v+(if a≤c then q else 0)) ∣
      2^c*(read k (a+2^d*2^q) c).2.1) : v ≤ totalCost a d c+c := by
  rw [(read_eval _ _ _).2.1] at paid
  push_cast at paid
  have := ((OrderTwo.pow c).mul (base_charge small bound q)).le paid
  omega

end Stripes.Bundle

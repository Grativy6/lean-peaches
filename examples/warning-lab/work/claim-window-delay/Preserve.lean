import LadderTest

noncomputable section
namespace Window.Delay
open Polynomial Stripes

-- The hypothesis on twice the first value is essential for a constant
-- nonzero reduction. Agreement of many higher digits need not follow.
theorem local_test (P : ℤ[X]) (b : ℕ)
    (twice : (2:ℤ)^b ∣ 2*P.eval 0)
    (initial : ∀ n≤degree2 P, (2:ℤ)^b ∣ P.eval (n:ℤ)-P.eval 0)
    (n : ℕ) : (2:ℤ)^b ∣ P.eval (n:ℤ)-P.eval 0 := by
  by_cases ne : P=0
  · simp [ne]
  obtain ⟨v,Q,h,nz,e⟩ := degree2_spec ne
  rw [h,eval_mul,eval_C] at twice
  rw [h,eval_mul,eval_mul,eval_C,eval_C,←mul_sub]
  by_cases zero : (Q.map red).natDegree=0
  · rw [←mul_assoc] at twice
    have d := remove_odd (constant_odd Q nz zero 0) twice
    have diff : 2 ∣ Q.eval (n:ℤ)-Q.eval 0 := by
      rw [← red_zero,map_sub,←eval_map_apply,←eval_map_apply,eq_C_of_natDegree_eq_zero zero,
        eval_C,eval_C,sub_self]
    rw [mul_comm 2] at d
    exact dvd_trans d (mul_dvd_mul_left _ diff)
  let R := Q-C (Q.eval 0)
  have same : (R.map red).natDegree=(Q.map red).natDegree := by
    rw [show R=Q-C (Q.eval 0) by rfl,Polynomial.map_sub,Polynomial.map_C,natDegree_sub_C]
  have nr : R.map red ≠ 0 := by
    intro he
    exact zero (by rw [←same,he,natDegree_zero])
  have st := finite_test b ((2:ℤ)^v) R nr (by
    intro i l
    rw [same,e] at l
    have a := initial _ l
    rw [h,eval_mul,eval_mul,eval_C,eval_C,←mul_sub] at a
    simpa only [R,eval_sub,eval_C] using a) n
  simpa only [R,eval_sub,eval_C] using st

theorem scale {c : ℕ} (pos : 0<c) (x : ℤ) (b : ℕ) :
    (2:ℤ)^(c.trailingZeros+b) ∣ (c:ℤ)*x ↔ (2:ℤ)^b ∣ x := by
  obtain ⟨u,odd,form⟩ := Window.Block.depth_form (Window.Block.true_depth pos)
  have eq := congrArg (fun n : ℕ => (n:ℤ)) form
  push_cast at eq
  rw [pow_add,eq,mul_assoc,Int.mul_dvd_mul_iff_left (by simp : (2:ℤ)^c.trailingZeros ≠ 0),mul_comm (u:ℤ)]
  exact ⟨remove_odd (by rw [Int.ofNat_dvd_natCast];exact odd.not_two_dvd_nat),fun d =>
    dvd_mul_of_dvd_left d _⟩

end Window.Delay

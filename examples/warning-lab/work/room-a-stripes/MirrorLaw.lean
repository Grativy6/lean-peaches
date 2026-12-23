import MirrorKernel
import RegularValue

noncomputable section
namespace Stripes.Mirror
open Polynomial Window.K

theorem extra_factors {k n a : ℕ} (hi : k ≤ n) (low : n < a) :
    (segment k n).eval (a:ℤ) * ((a-(n+1)).factorial:ℤ) =
      (segment k k).eval (a:ℤ) * ((a-(k+1)).factorial:ℤ) := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ i le ih =>
    have e : a-(i+1)=a-(i+2)+1 := by omega
    have fac : ((a-(i+1)).factorial:ℤ) =
        ((a:ℤ)-((i:ℤ)+1))*((a-(i+2)).factorial:ℤ) := by
      rw [e,Nat.factorial_succ,← e,Nat.cast_mul,Nat.cast_sub (by omega : i+1 ≤ a),Nat.cast_succ]
    rw [segment,eval_add,eval_mul,eval_sub,eval_X,eval_C,w,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le le),Nat.cast_zero,mul_zero,map_zero,zero_mul,
      eval_zero,add_zero,← ih (by omega),fac]
    ring

theorem sample_below {n k : ℕ} (le : k ≤ n) :
    (regularPoly n (n+1) n).eval (k:ℤ) =
      n.factorial*((-1:ℤ)^k*(k.factorial:ℤ)*(n-k).factorial*ways (n+1) k) := by
  have h := extra_factors le (Nat.lt_succ_self n)
  rw [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one,show n.succ-(k+1)=n-k by omega,
      Lift.segment_value] at h
  rw [regular_at _ _ _ _ le_rfl,h]
  ring

theorem signs {b n : ℕ} (lo : b ≤ n) :
    (-1:ℤ)^(n+1)*(-1)^(n-b) = -(-1:ℤ)^b := by
  rw [← pow_add,show n+1+(n-b)=2*(n-b)+(b+1) by omega,pow_add,pow_mul]
  simp [pow_succ]

theorem on_samples {b n : ℕ} (lo : b ≤ n) :
    (-1:ℤ)^(n+1)*(regularPoly n (n+1) n).eval ((n-b:ℕ):ℤ) =
    (regularPoly n (n+1) n).eval (b:ℤ) +
    n.factorial*(-2:ℤ)^(n+1)*(derivative (base n)).eval (b:ℤ) := by
  have eq := congrArg (Nat.cast : ℕ → ℤ) (complementary b (n-b))
  rw [Nat.add_sub_of_le lo,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at eq
  rw [sample_below (Nat.sub_le _ _),sample_below lo,slope_at _ _ lo,Nat.sub_sub_self lo,
      show (-2:ℤ)=(-1)*2 by decide,mul_pow]
  have l := signs lo
  linear_combination
    (n.factorial:ℤ)*(b.factorial:ℤ)*(n-b).factorial*
      (((ways (n+1) (n-b):ℤ)-2^(n+1))*l-(-1:ℤ)^b*eq)

/-- Reflection in the allowance variable. No convergence or divisibility
    hypothesis. With a = n+1 the polynomial is n! a! times the sum of
    the regular terms strictly below a. -/
theorem complement (n : ℕ) :
    C ((-1:ℤ)^(n+1))*(regularPoly n (n+1) n).comp (C (n:ℤ)-X) =
    regularPoly n (n+1) n+C ((n.factorial:ℤ)*(-2)^(n+1))*derivative (base n) := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (n+1) => (i.val:ℤ))
    (fun _ _ h => Fin.ext (Nat.cast_injective h))
  · intro i
    have le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    rw [eval_C_mul,eval_comp,eval_sub,eval_C,eval_X,← Nat.cast_sub le,eval_add,eval_C_mul]
    exact on_samples le
  · rw [Fintype.card_fin,max_lt_iff]
    have sub : (C (n:ℤ)-X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have bound := regular_degree n (n+1) n
    have der := (natDegree_derivative_le (base n)).trans (Nat.sub_le_sub_right (base_degree n) 1)
    refine ⟨(natDegree_C_mul_le _ _).trans_lt ?_,(natDegree_add_le _ _).trans_lt
      (max_lt (by omega) ((natDegree_C_mul_le _ _).trans_lt (by omega)))⟩
    rw [natDegree_comp]
    exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul bound sub)

end Stripes.Mirror

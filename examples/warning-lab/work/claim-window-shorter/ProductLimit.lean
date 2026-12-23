import NewPairs
noncomputable section
namespace Window.Shorter
open Polynomial Window.FiniteHits Window.Slots Finset

-- At a specified index there are at most i+1 summands.
theorem product_limit {a b u v : ℕ} {P Q : ℤ[X]} (p : Box P a (2^u))
    (q : Box Q b (2^v)) (i : ℕ) :
    ((P*Q).coeff i).natAbs ≤ 2^(u+v)*(i+1) := by
  rw [coeff_mul,pow_add]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ antidiagonal i, 2^u*2^v := by
        apply sum_le_sum
        intro j _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (p.bound _) (q.bound _)
    _ = _ := by rw [sum_const,Finset.Nat.card_antidiagonal,smul_eq_mul,Nat.mul_comm]

theorem index_limit {d i : ℕ} (le : i≤2*d) : i+1≤2^(d+1) := by
  rw [pow_succ]
  have := Nat.lt_two_pow_self (n:=d)
  omega

theorem bounded_product {a b u v d : ℕ} {P Q : ℤ[X]} (p : Box P a (2^u))
    (q : Box Q b (2^v)) (i : ℕ) (small : i≤2*d) :
    ((P*Q).coeff i).natAbs ≤ 2^(u+v+(d+1)) := by
  rw [pow_add]
  exact (product_limit p q i).trans (Nat.mul_le_mul_left _ (index_limit small))

theorem derivative_box {k u : ℕ} {P : ℤ[X]} (p : Box P k (2^u)) :
    Box P.derivative k (2^(k+u)) := by
  rw [←hasseDeriv_one',pow_add]
  exact p.hasse _

theorem wr_limit {P Q : ℤ[X]} {d H : ℕ} (p : Box P d (2^H)) (q : Box Q d (2^H))
    (i : ℕ) : ((wr P Q).coeff i).natAbs ≤ 2^(2*H+2*d+2) := by
  by_cases low : i≤2*d
  · rw [wr,coeff_sub,show 2*H+2*d+2=(d+H+H+(d+1))+1 by omega,pow_succ,mul_two]
    apply (Int.natAbs_sub_le _ _).trans
    refine Nat.add_le_add (bounded_product (derivative_box p) q i low) ?_
    simpa only [show H+(d+H)=d+H+H by omega] using bounded_product p (derivative_box q) i low
  · have deg := (wr_degree P Q).trans (Nat.add_le_add p.deg q.deg)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (wr P Q).natDegree < i)]
    exact Nat.zero_le _

end Window.Shorter

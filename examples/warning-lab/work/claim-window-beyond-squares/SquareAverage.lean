import IntervalCost
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {z s t a b R : ℕ}

def part (z n a : ℕ) : ℚ := if a∣n then a*weight z a else 0

theorem piece (z s t a b : ℕ) :
    (∑ n∈Ioc s (s+t), part z n a*part z n b) =
    (occurs s t (a.lcm b):ℚ)*((a:ℚ)*weight z a*(b*weight z b)) := by
  rw [occurs,←nsmul_eq_mul,←sum_const,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases l : a∣n <;> by_cases r : b∣n <;> simp [part,Nat.lcm_dvd_iff,l,r]

theorem square_sum (z s t : ℕ) :
    (∑ n∈Ioc s (s+t),probe z n^2) ≤
    t*mass z+(∑ i∈Icc 1 z,fee z i)^2 := by
  have each (n : ℕ) : probe z n ^ 2 = ∑ a∈Icc 1 z,∑ b∈Icc 1 z,part z n a*part z n b := by
    rw [pow_two,probe,sum_mul]
    exact sum_congr rfl fun a _ => by rw [mul_sum];rfl
  simp_rw [each]
  rw [sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  simp_rw [piece]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (main_bound z)
    (Nat.cast_nonneg t)) _)
  rw [pow_two,mul_sum,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun j hj => pair_error s t hi hj

theorem total (s t : ℕ) (big : 2≤R) :
    (∑ n∈Ioc s (s+t),probe (2^(4*R)) n^2) ≤
    t*mass (2^(4*R)) + ((2:ℚ)^(4*R))^3 :=
  (square_sum ..).trans (add_le_add_right (fee_limit (by omega)) _)

theorem local_sieve (big : 2≤R) {u : Finset ℕ}
    (spec : ∀ p∈u, p.Prime ∧ 2^(4*R)<p ∧ s<p ∧ p≤s+t) :
    R*u.card≤ t+(2^(4*R))^3 := by
  let z : ℕ := 2^(4*R)
  have sub : u⊆Ioc s (s+t) :=
    fun p hp => mem_Ioc.mpr (spec p hp).2.2
  have value : (∑ p∈u,probe z p^2) = (u.card:ℚ)*(mass z)^2 := by
    have eq := sum_congr (s₁:=u) rfl (fun p hp => congrArg (·^2)
      (on_prime (spec p hp).1 (spec p hp).2.1 (Nat.two_pow_pos _)))
    rw [sum_const,nsmul_eq_mul] at eq
    exact eq
  have cap := sum_le_sum_of_subset_of_nonneg (f:=fun p => probe z p^2) sub
    (fun _ _ _ => sq_nonneg _)
  rw [value] at cap
  have up : (u.card:ℚ)*(mass z)^2 ≤ t*mass z + (z:ℚ)^3 := by
    apply cap.trans
    have eq : (z:ℚ)=2^(4*R) := by simp [z]
    rw [eq]
    exact total s t big
  have lo : (R:ℚ)≤mass z := funded _
  have unit : (1:ℚ)≤mass z := le_trans (by exact_mod_cast (by omega : 1≤R)) lo
  have out : (R:ℚ)*u.card ≤ t+(z:ℚ)^3 := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one unit)
    rw [add_mul]
    calc
      _ ≤ (u.card:ℚ)*(mass z)^2 := by rw [mul_comm (R:ℚ),mul_assoc,pow_two];gcongr
      _ ≤ _ := up.trans (add_le_add_right (le_mul_of_one_le_right (by positivity) unit) _)
  exact_mod_cast out

end Window.Beyond.Filtering

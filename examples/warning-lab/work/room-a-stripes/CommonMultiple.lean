import ShortProducts

/- A small common denominator without prime estimates. If j>n-k,
   every summand in the binomial addition formula chooses a positive
   number of places from j. That number divides the old denominator. -/
namespace Stripes.Binary
open Finset

def Common (n d : ℕ) := 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ n → j ∣ d

theorem choose_strip {j r : ℕ} (pos : 0 < r) (low : r ≤ j) :
    j ∣ j.choose r*r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  refine ⟨b.choose a,?_⟩
  rw [Nat.choose_succ_succ',add_mul,Nat.choose_succ_right_eq,← mul_add,
    show a+1+(b-a)=b+1 by omega,mul_comm]

theorem choose_cover {n k d : ℕ} (prev : Common (n-k) d) (balance : k ≤ n-k) :
    Common n (n.choose k*d) := by
  refine ⟨Nat.mul_pos (Nat.choose_pos (by omega)) prev.1,?_⟩
  intro j pos low
  by_cases small : j ≤ n-k
  · exact dvd_mul_of_dvd_right (prev.2 j pos small) _
  have eq : n.choose k =
      ∑ r ∈ range (k+1), j.choose r*(n-j).choose (k-r) := by
    conv_lhs => rw [← Nat.add_sub_of_le low]
    rw [Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [eq,sum_mul]
  apply dvd_sum
  intro r mem
  have cap := mem_range_succ_iff.mp mem
  by_cases zero : r=0
  · subst r
    simp [Nat.choose_eq_zero_of_lt (by omega : n-j < k)]
  by_cases greater : j < r
  · simp [Nat.choose_eq_zero_of_lt greater]
  obtain ⟨a,rfl⟩ := prev.2 r (by omega) (by omega)
  convert dvd_mul_of_dvd_left (choose_strip (by omega : 0<r) (by omega : r ≤ j))
    ((n-j).choose (k-r)*a) using 1
  ring

theorem choose_pair {n : ℕ} (odd : n/2 ≠ n-n/2) :
    n.choose (n/2) ≤ 2^(n-1) := by
  have sub : ({n/2,n-n/2} : Finset ℕ) ⊆ range (n+1) := by
    intro x mem
    simp only [mem_insert,mem_singleton] at mem
    exact mem_range.mpr (by omega)
  have le := sum_le_sum_of_subset (f:=n.choose) sub
  rw [sum_pair odd,Nat.choose_symm (by omega),Nat.sum_range_choose] at le
  have eq : 2^(n-1)*2=2^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem common_bound (n : ℕ) : ∃ d, Common n d ∧ d ≤ 2^(2*n-2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : n ≤ 1
    · exact ⟨1,⟨by decide,fun j pos le => by rw [show j=1 by omega]⟩,
        Nat.two_pow_pos _⟩
    obtain ⟨d,prev,cost⟩ := ih (n-n/2) (by omega)
    refine ⟨_,choose_cover prev (by omega : n/2 ≤ n-n/2),?_⟩
    by_cases center : n/2=n-n/2
    · apply (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) cost).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.mul_le_mul (choose_pair center) cost).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Stripes.Binary

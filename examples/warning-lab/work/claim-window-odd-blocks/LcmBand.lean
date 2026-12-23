import FourTimes

namespace Window.Block
open Finset Window.K Window.Warning Chebyshev

-- A binomial bridge between the divisors below and above a split.
-- Put r = n-d and j = s-r. Then
-- j*C(s,j)*C(n,s) = C(n,r)*d*C(d-1,j-1).
theorem across_split (n s d : ℕ) (lo : n-s < d) (hi : d ≤ n) (le : s ≤ n) :
    d ∣ n.choose s * Nat.lcmUpto s := by
  let r := n-d
  have small : r < s := by unfold r;omega
  have div := mul_choose_dvd_lcmUpto (n:=s) (k:=s-r) (by omega) (by omega)
  apply dvd_trans _ (Nat.mul_dvd_mul_left (n.choose s) div)
  rw [Nat.choose_symm small.le,←Nat.mul_assoc,Nat.mul_right_comm,
    Nat.choose_mul small.le,show n-r=d by unfold r;omega,Nat.mul_assoc]
  apply dvd_mul_of_dvd_right
  have eq : d.choose (s-r)*(s-r) = d*(d-1).choose (s-r-1) := by
    have h := Nat.add_one_mul_choose_eq (d-1) (s-r-1)
    rw [Nat.sub_add_cancel (by omega : 1≤d),Nat.sub_add_cancel (by omega : 1 ≤ s-r)] at h
    exact h.symm
  exact ⟨_,eq⟩

theorem lcm_bridge (n s : ℕ) (le : s ≤ n-s) :
    Nat.lcmUpto n ∣ n.choose s * Nat.lcmUpto (n-s) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨pos,hi⟩ := mem_Icc.mp hd
  change d ∣ _
  by_cases short : d ≤ n-s
  · apply dvd_mul_of_dvd_right
    exact Finset.dvd_lcm (s:=Icc 1 (n-s)) (f:=id) (b:=d) (mem_Icc.mpr ⟨pos,short⟩)
  · exact dvd_trans (across_split n s d (by omega) hi (by omega))
      (Nat.mul_dvd_mul_left _ (Nat.lcmUpto_dvd_lcmUpto le))

theorem half_choose (s : ℕ) : (2*s+1).choose s ≤ 4^s := by
  have sub : ({s,s+1} : Finset ℕ) ⊆ range (2*s+1+1) := by
    intro d hd
    simp at hd ⊢
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i => (2*s+1).choose i) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair (by omega : s ≠ s+1),Nat.choose_symm_half,Nat.sum_range_choose,
    Nat.pow_succ,Nat.pow_mul] at h
  change _ ≤ 4^s*2 at h
  omega

theorem half_price (n s : ℕ) (lo : 2*s ≤ n) (hi : n ≤ 2*s+1) :
    Nat.lcmUpto n ≤ 4^s * Nat.lcmUpto (n-s) := by
  have h := lcm_bridge n s (by omega)
  have p := Nat.mul_pos (Nat.choose_pos (by omega : s≤n)) (Nat.lcmUpto_pos (n-s))
  have bound : n.choose s ≤ 4^s := by
    rcases (by omega : n=2*s ∨ n=2*s+1) with rfl|rfl
    · simpa [Nat.pow_mul] using (Nat.choose_le_two_pow (2*s) s)
    · exact half_choose s
  exact (Nat.le_of_dvd p h).trans (Nat.mul_le_mul_right _ bound)

theorem lcm_band (n : ℕ) (lo : 3 ≤ n) :
    32 * Nat.lcmUpto n ≤ 3 * 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 4
    · have h : n=3 ∨ n=4 := by omega
      rcases h with rfl|rfl <;> decide +kernel
    obtain ⟨s,eq⟩ := Nat.even_or_odd' n
    have h := ih (n-s) (by omega) (by omega)
    calc
      _ ≤ 32 * (4^s * Nat.lcmUpto (n-s)) :=
        Nat.mul_le_mul_left _ (half_price n s (by omega) (by omega))
      _ = 4^s * (32*Nat.lcmUpto (n-s)) := by ring
      _ ≤ 4^s*(3*4^(n-s)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [Nat.mul_left_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega : s≤n)]

theorem sharp_band (n k : ℕ) (lo : 3 ≤ k) (odd : Odd k) (hit : Extra n k) :
    8*(n+1) ≤ 3 * 2^(2*k) := by
  obtain ⟨m,rfl⟩ := odd
  have d := four_lcm _ _ (by omega) hit
  have h := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (by decide : 0<4)) d
  rw [Nat.pow_mul]
  have q := lcm_band _ lo
  exact (show 8*(n+1) ≤ 32*Nat.lcmUpto (2*m+1) by omega).trans q

theorem best_numerator (c : ℕ) :
    (∀ n k, 3 ≤ k → Odd k → Extra n k → 8*(n+1) ≤ c * 2^(2*k)) ↔ 3 ≤ c := by
  constructor
  · intro h
    have h' := h 23 3 (by decide) ⟨1,rfl⟩ ((power_iff _ _).mpr
      ⟨by decide,11,by have eq := congrArg Prod.snd (along_exact 23 3)
                       exact eq.symm.trans (by decide +kernel)⟩)
    omega
  · exact fun ge n k lo odd h => (sharp_band n k lo odd h).trans (Nat.mul_le_mul_right _ ge)

end Window.Block

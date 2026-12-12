import clients.PrimeCode

/-! A single prime turn acts on every one of its squarefree multiples.
The aggregate correction can absorb a fixed cubic allowance. -/
namespace CleanPeaches.PrimeSigns
open Finset

theorem rh_of_cubic {C : ℕ} (h : ∀ K : ℕ, ∃ H ≥ K, score H ≤ average H + C*H^3) :
    _root_.RiemannHypothesis := by
  apply rh_of_moments (d:=0)
  intro k kp
  refine ⟨(C+1)^k * (factor k + 1),fun K ↦ ?_⟩
  obtain ⟨H,late,cheap⟩ := h (max 1 K)
  have hp : 0 < H := (le_max_left ..).trans late
  have upper : score H ≤ (C+1)*max (average H) (H^3) := by
    apply cheap.trans
    rw [add_mul,one_mul,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left C (le_max_right ..)) (le_max_left ..)
  refine ⟨H,(le_max_right ..).trans late,(Nat.pow_le_pow_left upper k).trans ?_⟩
  rw [mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  rcases le_total (H^3) (average H) with le|le
  · rw [max_eq_left le]
    exact (moment_average hp kp).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [max_eq_right le,←pow_mul]
  exact (Nat.pow_le_pow_right hp (by omega : 3*k ≤ 3*k+(0+1))).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem rh_of_aggregate {C : ℕ}
    (h : ∀ K : ℕ, ∃ H ≥ K, ∑ p ∈ primes H, gain H (primes H) p ≤ (C:ℚ)*H^3) :
    _root_.RiemannHypothesis := by
  apply rh_of_cubic (C:=C)
  intro K
  obtain ⟨H,late,low⟩ := h K
  rw [signed,sub_le_iff_le_add',add_comm] at low
  exact ⟨H,late,by rw [add_comm];exact_mod_cast low⟩

theorem rh_of_prime_flips {C : ℕ}
    (h : ∀ K : ℕ, ∃ H ≥ K, ∀ p ∈ primes H, gain H (primes H) p ≤ (C:ℚ)*H^2) :
    _root_.RiemannHypothesis := by
  apply rh_of_aggregate (C:=C)
  intro K
  obtain ⟨H,late,pay⟩ := h K
  have cap : (primes H).card ≤ H := by
    refine (card_filter_le ..).trans ?_
    simp [ParityGraph.labels]
  refine ⟨H,late,(sum_le_card_nsmul _ _ _ pay).trans ?_⟩
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (by positivity :
    (0:ℚ) ≤ C*H^2)).trans_eq (by ring)

theorem prime_forced (no : ¬_root_.RiemannHypothesis) (C : ℕ) :
    ∃ K : ℕ, ∀ H ≥ K, ∃ p ∈ primes H, (C:ℚ)*H^2 < gain H (primes H) p := by
  by_contra! h
  exact no (rh_of_prime_flips h)

end CleanPeaches.PrimeSigns

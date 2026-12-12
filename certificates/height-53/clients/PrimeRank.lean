import clients.PrimeTotal

/-! A comparison with multiplicative sign assignments alone suffices.
The threshold in the final condition uses the number of primes, and
each labeling makes exactly one independent choice per prime. -/
noncomputable section
namespace CleanPeaches.PrimeSigns
open Finset Filter

def Frequent (d : ℕ) : Prop := ∀ K : ℕ, ∃ H ≥ K, (masks H).card ≤ H^d * count H

def Moments (d : ℕ) : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ K : ℕ,
    ∃ H ≥ K, score H ^ k ≤ C * H^(3*k+(d+1))

theorem power_under {d : ℕ} (hyp : Moments d) {ε : ℝ} (p : 0 < ε) :
    ∀ K : ℕ, ∃ H ≥ K, 0 < H ∧ (score H:ℝ) ≤ (H:ℝ)^ε * (H:ℝ)^3 := by
  obtain ⟨k,large⟩ := exists_nat_gt (((d:ℝ)+2)/ε)
  have kp : 0 < k := by
    exact_mod_cast (show (0:ℝ) < k from (by positivity : 0 < ((d:ℝ)+2)/ε).trans large)
  obtain ⟨C,cheap⟩ := hyp k kp
  intro K
  obtain ⟨H,late,good⟩ := cheap (max (K+1) C)
  have hp : 0 < H := by omega
  have one : (1:ℝ) ≤ H := by exact_mod_cast hp
  have cap : score H ^ k ≤ H^(3*k+(d+2)) := by
    apply good.trans
    apply (Nat.mul_le_mul_right _ (show C ≤ H by omega)).trans_eq
    rw [show 3*k+(d+2) = (3*k+(d+1))+1 by omega,pow_succ,mul_comm]
  refine ⟨H,by omega,hp,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) kp.ne').mp
  apply (show (score H:ℝ)^k ≤ (H:ℝ)^(3*k+(d+2)) by exact_mod_cast cap).trans
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity),← pow_mul,pow_add,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le one
  push_cast
  exact ((div_lt_iff₀' p).mp large).le

theorem actual_under {d : ℕ} (hyp : Moments d) {ε : ℝ} (p : 0 < ε) :
    SignMoments.EnergyAt ε := by
  intro K
  obtain ⟨H,late,hp,upper⟩ := power_under hyp p K
  let r := (H:ℝ)^ε
  have one : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hp) p.le
  let k := ⌊r⌋₊
  have kp : 0 < k := Nat.floor_pos.mpr one
  have le : (k:ℝ) ≤ r := Nat.floor_le (zero_le_one.trans one)
  have close : r < k+1 := Nat.lt_floor_add_one r
  have big : (1:ℝ) ≤ k := by exact_mod_cast kp
  have e : (score H:ℝ) ≤ 128*(k:ℝ)^2*(H:ℝ)^3 := by
    refine upper.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    change r ≤ _
    nlinarith only [close,big,sq_nonneg ((k:ℝ)-1)]
  exact ⟨H,late,k,kp,le,by change score H ≤ _;exact_mod_cast e⟩

theorem rh_of_moments {d : ℕ} (hyp : Moments d) : _root_.RiemannHypothesis :=
  SignMoments.rh_of_energy_powers fun _ p ↦ actual_under hyp p

theorem of_frequent {d : ℕ} (freq : Frequent d) : Moments d := by
  intro k kp
  refine ⟨factor k,fun K ↦ ?_⟩
  obtain ⟨H,late,many⟩ := freq (max K 1)
  exact ⟨H,(le_max_left ..).trans late,energy_upper ((le_max_right ..).trans late) kp many⟩

theorem power_at {d : ℕ} (freq : Frequent d) {ε : ℝ} (p : 0 < ε) :
    ∀ K : ℕ, ∃ H ≥ K, 0 < H ∧ (score H:ℝ) ≤ (H:ℝ)^ε * (H:ℝ)^3 :=
  power_under (of_frequent freq) p

theorem actual_at {d : ℕ} (freq : Frequent d) {ε : ℝ} (p : 0 < ε) :
    SignMoments.EnergyAt ε := actual_under (of_frequent freq) p

theorem rh_of_prime_rank {d : ℕ} (freq : Frequent d) : _root_.RiemannHypothesis :=
  SignMoments.rh_of_energy_powers fun _ p ↦ actual_at freq p

theorem rare (h : ¬_root_.RiemannHypothesis) (d : ℕ) :
    ∀ᶠ H : ℕ in atTop, H^d * count H < 2^(primes H).card := by
  simp only [← size,eventually_atTop]
  by_contra! high
  exact h (rh_of_prime_rank (d:=d) high)

end CleanPeaches.PrimeSigns

import clients.EvenMoments

/-! High-moment comparison for ties or larger values.
The same coloring is used on every graph. -/
namespace CleanPeaches.SignMoments
open Finset ParityGraph

theorem power_sum {H : ℕ} (hp : 0 < H) (k : ℕ) (f : ℕ → ℕ) :
    H * (∑ i ∈ range H, f i)^k ≤ H^k * ∑ i ∈ range H, f i ^ k := by
  have real : (0:ℝ) < H := by positivity
  have h := (convexOn_pow (𝕜:=ℝ) k).map_sum_le (t:=range H)
    (w:=fun _ ↦ 1/(H:ℝ)) (p:=fun i ↦ (f i:ℝ)) (fun _ _ ↦ by positivity)
    (by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self real.ne'])
    (fun _ _ ↦ Set.mem_Ici.mpr (by positivity))
  simp only [smul_eq_mul,one_div,←div_eq_inv_mul,←Finset.sum_div,div_pow] at h
  have v := (div_le_div_iff₀ (by positivity : 0 < (H:ℝ)^k) real).mp h
  rw [mul_comm,mul_comm _ ((H:ℝ)^k)] at v
  exact_mod_cast v

theorem all_colors {H : ℕ} (hp : 0 < H) (k : ℕ) :
    ∑ S ∈ colors H, energy H S ^ k ≤ 2^H*(8*k)^(2*k)*H^(3*k) := by
  have step (S : Finset ℕ) (_ : S ∈ colors H) :
      H * energy H S ^ k ≤ H^k * ∑ t ∈ range H, (imbalance (graphs H t) S).natAbs ^ (2*k) := by
    simpa only [energy,pow_mul] using power_sum hp k
      (fun t ↦ (imbalance (graphs H t) S).natAbs ^ 2)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  apply (sum_le_sum step).trans
  rw [← mul_sum,sum_comm]
  have h := sum_le_card_nsmul (range H)
    (fun t ↦ ∑ S ∈ colors H, (imbalance (graphs H t) S).natAbs ^ (2*k))
    (2^H*(8*k*H)^(2*k)) (fun t _ ↦ graph H ((t+1)*H) k)
  rw [card_range,smul_eq_mul] at h
  apply (Nat.mul_le_mul_left _ h).trans_eq
  rw [mul_pow,show 3*k=k+2*k by omega,pow_add]
  ring

theorem tail {H : ℕ} (hp : 0 < H) (k : ℕ) :
    count H * energy H (actual H)^k ≤ 2^H*(8*k)^(2*k)*H^(3*k) := by
  have low := sum_le_sum (s:=atLeastActual H) (fun S hs ↦
    Nat.pow_le_pow_left (mem_filter.mp hs).2 k)
  rw [sum_const,smul_eq_mul] at low
  exact low.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ Nat.zero_le _)).trans (all_colors hp k))

theorem power {H d : ℕ} (hp : 0 < H) (many : 2^H ≤ d * count H) (k : ℕ) :
    energy H (actual H)^k ≤ d * (8*k)^(2*k)*H^(3*k) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^H)
  apply (Nat.mul_le_mul_right _ many).trans
  rw [mul_assoc d]
  exact (Nat.mul_le_mul_left d (tail hp k)).trans_eq (by ring)

theorem recover {H k : ℕ} (hp : 0 < H) (kp : 0 < k) (many : 2^H ≤ 2^k * count H) :
    energy H (actual H) ≤ 128*k^2*H^3 := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) kp.ne').mp
  apply (power hp many k).trans_eq
  rw [pow_mul _ 2 k,pow_mul _ 3 k,←mul_pow,←mul_pow]
  ring

end CleanPeaches.SignMoments

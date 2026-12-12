import clients.RadicalCount

/-! The all-prime moment bound uses only actual prime sign assignments.
No independence between the labels of a product or between graphs is
assumed. -/
namespace CleanPeaches.PrimeSigns
open Finset

theorem one_word {m : ℕ} (w : Fin m → ℕ) (S : Finset ℕ) : reading w S ≤ 1 := by
  exact (le_abs_self _).trans_eq (by simp [reading,abs_prod,magnitude])

theorem full_moment (H : ℕ) {k : ℕ} (kp : 0 < k) :
    ∑ S ∈ masks H, total H S ^ (4*k) ≤ ((masks H).card * factor k * H^(2*k+1):ℤ) := by
  have ex (S : Finset ℕ) : total H S ^ (4*k) = ∑ w ∈ words H (4*k), reading w S :=
    sum_pow' (active H) (value S) _
  simp only [ex]
  rw [sum_comm,←sum_filter_ne_zero]
  have small (w : Fin (4*k) → ℕ) (_ : w ∈ kept H k) :
      (∑ S ∈ masks H, reading w S) ≤ ((masks H).card:ℤ) := by
    simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul (masks H) (reading w) 1
      (fun S _ ↦ one_word w S)
  apply (sum_le_card_nsmul _ _ _ small).trans
  rw [nsmul_eq_mul,mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count_kept H kp) (by positivity)

theorem one_graph (H n : ℕ) {k : ℕ} (kp : 0 < k) :
    ∑ S ∈ masks H, (imbalance (ParityGraph.edges H n) S).natAbs ^ (2*k) ≤
      (masks H).card * factor k * H^(2*k+1) := by
  apply (Nat.cast_le (α:=ℤ)).mp
  simp only [Nat.cast_sum,Nat.cast_pow,Int.natCast_natAbs,SignMoments.even_abs,
    Nat.cast_mul]
  have h := dominate H n (2*k)
  rw [show 2*(2*k)=4*k by omega] at h
  exact h.trans (full_moment H kp)

theorem all_graphs {H k : ℕ} (hp : 0 < H) (kp : 0 < k) :
    ∑ S ∈ masks H, energy H S ^ k ≤ (masks H).card * factor k * H^(3*k+1) := by
  have step (S : Finset ℕ) (_ : S ∈ masks H) :
      H * energy H S ^ k ≤ H^k *
        ∑ t ∈ range H, (imbalance (ParityGraph.graphs H t) S).natAbs ^ (2*k) := by
    simpa only [energy,pow_mul] using SignMoments.power_sum hp k
      (fun t ↦ (imbalance (ParityGraph.graphs H t) S).natAbs ^ 2)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  apply (sum_le_sum step).trans
  rw [← mul_sum,sum_comm]
  have h := sum_le_card_nsmul (range H)
    (fun t ↦ ∑ S ∈ masks H, (imbalance (ParityGraph.graphs H t) S).natAbs ^ (2*k))
    ((masks H).card * factor k * H^(2*k+1)) (fun t _ ↦ one_graph H ((t+1)*H) kp)
  rw [card_range,smul_eq_mul] at h
  apply (Nat.mul_le_mul_left _ h).trans_eq
  rw [show 3*k+1=k+(2*k+1) by omega,pow_add H k (2*k+1)]
  ring

def high (H threshold : ℕ) := (masks H).filter fun S ↦ threshold ≤ energy H S

theorem above {H k : ℕ} (hp : 0 < H) (kp : 0 < k) (x : ℕ) :
    (high H x).card * x ^ k ≤ (masks H).card * factor k * H^(3*k+1) := by
  have low := sum_le_sum (s:=high H x) (fun S hs ↦ Nat.pow_le_pow_left (mem_filter.mp hs).2 k)
  rw [sum_const,smul_eq_mul] at low
  exact low.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ Nat.zero_le _)).trans (all_graphs hp kp))

theorem energy_limit {H d k : ℕ} (hp : 0 < H) (kp : 0 < k) (x : ℕ)
    (many : (masks H).card ≤ H^d * (high H x).card) : x ^ k ≤ factor k * H^(3*k+(d+1)) := by
  have pos : 0 < (masks H).card := by rw [size];positivity
  apply le_of_mul_le_mul_left _ pos
  apply (Nat.mul_le_mul_right _ many).trans
  rw [mul_assoc (H^d)]
  apply (Nat.mul_le_mul_left _ (above hp kp x)).trans_eq
  rw [show 3*k+(d+1)=d+(3*k+1) by omega,pow_add H d (3*k+1)]
  ring

theorem tail {H k : ℕ} (hp : 0 < H) (kp : 0 < k) :
    count H * score H ^ k ≤ (masks H).card * factor k * H^(3*k+1) :=
  above hp kp (score H)

theorem energy_upper {H d k : ℕ} (hp : 0 < H) (kp : 0 < k)
    (many : (masks H).card ≤ H^d * count H) :
    score H ^ k ≤ factor k * H^(3*k+(d+1)) :=
  energy_limit hp kp (score H) many

end CleanPeaches.PrimeSigns

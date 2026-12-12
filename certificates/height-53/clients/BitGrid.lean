import clients.BinaryMatrix

/-! A sufficient arithmetic condition using only the H by H parity
matrices at multiples of H. One sign is chosen for all H addresses. -/
namespace CleanPeaches.BinaryMatrix
open Finset HalfReturn

theorem fill {v : ℤ} (unit : |v| = 1) (H : ℕ) :
    pay v (H^2) ≤ 9*H^3 + H*bill v H := by
  have block (i : ℕ) (lt : i < H) :
      (∑ j ∈ range H, (v*delta (i*H+j)).toNat) ≤ H*(9*H+charge v H ((i+1)*H)) := by
    have bound (j : ℕ) (hj : j ∈ range H) :=
      sampled lt (Nat.le_add_right (i*H) j) (by
        rw [Nat.succ_mul]
        exact Nat.add_le_add_left (mem_range.mp hj).le _) unit
    simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul _ _ _ bound
  have upto (k : ℕ) (le : k ≤ H) : pay v (k*H) ≤
      9*k*H^2 + H*(∑ i ∈ range k, charge v H ((i+1)*H)) := by
    induction k with
    | zero => simp [pay]
    | succ k ih =>
      have h := ih (by omega)
      unfold pay at *
      rw [Nat.succ_mul,sum_range_add,sum_range_succ]
      exact (Nat.add_le_add h (block k le)).trans_eq (by ring)
  rw [sq]
  exact (upto H le_rfl).trans_eq (by unfold bill;ring)

theorem rh_of_bits {C : ℕ} (low : ∀ K : ℕ, ∃ H ≥ K, cost H ≤ C * H^2) :
    _root_.RiemannHypothesis := by
  apply rh_of_signed_area (C:=9+C)
  intro K
  obtain ⟨H,late,h⟩ := low K
  have consequence {v : ℤ} (unit : |v| = 1) (cap : bill v H ≤ C*H^2) :
      pay v (H^2) ≤ (9+C)*H^3 :=
    (fill unit H).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left H cap) _).trans_eq (by ring))
  rcases min_le_iff.mp h with l|r
  · exact ⟨H,late,1,by decide,consequence (by decide) l⟩
  · exact ⟨H,late,-1,by decide,consequence (by decide) r⟩

theorem defeat (h : ¬ _root_.RiemannHypothesis) : ∀ C : ℕ, ∃ K : ℕ,
    ∀ H ≥ K, C*H^2 < bill 1 H ∧ C*H^2 < bill (-1) H := by
  intro C
  have no : ¬ ∀ K : ℕ, ∃ H ≥ K, cost H ≤ C*H^2 := fun x ↦ h (rh_of_bits x)
  push Not at no
  obtain ⟨K,all⟩ := no
  exact ⟨K,fun H late ↦ lt_min_iff.mp (all H late)⟩

end CleanPeaches.BinaryMatrix

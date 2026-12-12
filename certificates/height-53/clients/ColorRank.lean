import clients.EdgeEnergy

/-! Quantify the difference between an existence result over colorings
and a test of the actual coloring. Ties with the actual score count. -/
namespace CleanPeaches.ParityGraph
open Finset

def atLeastActual (H : ℕ) := (colors H).filter fun S ↦ energy H (actual H) ≤ energy H S

def count (H : ℕ) := (atLeastActual H).card

theorem actual_mem (H : ℕ) : actual H ∈ atLeastActual H := mem_filter.mpr ⟨valid H,le_rfl⟩

theorem rank_bound (H : ℕ) :
    count H * energy H (actual H) ≤ 2^H * totalEdges H := by
  have point (s : Finset ℕ) (h : s ∈ atLeastActual H) : energy H (actual H) ≤ energy H s :=
    (mem_filter.mp h).2
  have low := sum_le_sum point
  rw [sum_const,smul_eq_mul] at low
  rw [← exact_mean]
  exact low.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _))

theorem compare {H d : ℕ} (many : 2^H ≤ d*count H) :
    energy H (actual H) ≤ d * totalEdges H := by
  have h := Nat.mul_le_mul_left d (rank_bound H)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^H)
  exact (Nat.mul_le_mul_right _ many).trans ((mul_assoc d _ _).le.trans
    (h.trans_eq (by ring)))

theorem rh_of_average {d : ℕ}
    (pay : ∀ K : ℕ, ∃ H ≥ K, energy H (actual H) ≤ d * totalEdges H) :
    _root_.RiemannHypothesis := by
  apply rh_of_energy (C:=d)
  intro K
  obtain ⟨H,late,p⟩ := pay K
  exact ⟨H,late,p.trans (Nat.mul_le_mul_left _ (total_le H))⟩

theorem rh_of_rank {d : ℕ} (frequent : ∀ K : ℕ, ∃ H ≥ K, 2^H ≤ d * count H) :
    _root_.RiemannHypothesis := by
  apply rh_of_average (d:=d)
  intro K
  obtain ⟨H,late,p⟩ := frequent K
  exact ⟨H,late,compare p⟩

theorem rare (h : ¬_root_.RiemannHypothesis) (d : ℕ) :
    ∃ K : ℕ, ∀ H ≥ K, d * count H < 2^H := by
  by_contra! many
  exact h (rh_of_rank many)

theorem prevalence (h : ¬_root_.RiemannHypothesis) :
    Filter.Tendsto (fun H : ℕ ↦ (count H:ℝ)/(2:ℝ)^H) Filter.atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x p
    exact Filter.Eventually.of_forall fun _ ↦ p.trans_le (by positivity)
  intro ε p
  obtain ⟨d,dp⟩ := exists_nat_gt (1/ε)
  obtain ⟨K,late⟩ := rare h d
  apply Filter.eventually_atTop.mpr
  refine ⟨K,fun H high ↦ ?_⟩
  have less : (d:ℝ)*count H < 2^H := by exact_mod_cast late H high
  have one := (div_lt_iff₀ p).mp dp
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left less p,mul_le_mul_of_nonneg_right one.le
    (Nat.cast_nonneg (α:=ℝ) (count H))]

end CleanPeaches.ParityGraph

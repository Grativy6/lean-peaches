import DivisorCount
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

def toll (L T : ℕ) := 4*(L^2*T)

theorem available (n : ℕ) : ∃ T : ℕ, T^5≤29^5*n ∧ ∀ m≤n, m.divisors.card≤T := by
  let s := range (n+1)
  obtain ⟨m,hm,h⟩ := exists_max_image s (fun i => i.divisors.card)
    ⟨n,mem_range.mpr (Nat.lt_succ_self _)⟩
  exact ⟨m.divisors.card,(tau_fifth _).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hm))),
    fun i hi => h _ (mem_range.mpr (Nat.lt_succ_of_le hi))⟩

theorem last_fee (L T k : ℕ) : 4*(L*(T*(L*(k/(toll L T+1)))))≤k := by
  have le := (Nat.mul_le_mul_right (k/(toll L T+1)) (Nat.le_succ (toll L T))).trans
    (Nat.mul_div_le k (toll L T+1))
  exact le_trans (le_of_eq (by unfold toll;ring)) le

end Window.FactorGap

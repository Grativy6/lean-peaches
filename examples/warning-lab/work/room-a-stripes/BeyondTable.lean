import StripeOrigin

namespace Stripes
open Window.Settling Window.Roots

/-- Four lifts at A=68, one for each possible ending modulo 4. -/
def deeper : List ℕ := [25419289676,17735462621,16624275814,8940448759]

def fresh (b : ℕ) : Bool :=
  decide (b < 2^35 ∧ b%32 ≠ 14 ∧ b%32 ≠ 27) &&
  !covered b && checkTrace b 35 68 38 69 (134,134,134) (2,0,0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem deeper_checked : deeper.all fresh := by decide +kernel

theorem covered_period {b k : ℕ} (rem : k % 2^35 = b) (empty : covered b = false) :
    covered k = false := by
  have bound : table.all (fun t => decide (t.bits ≤ 35)) := by decide +kernel
  by_contra bad
  have yes : covered k := by simp_all only [Bool.not_eq_false]
  obtain ⟨u,mem,hit⟩ := List.any_eq_true.mp yes
  have le : u.bits ≤ 35 := of_decide_eq_true (List.all_eq_true.mp bound u mem)
  have other : covered b := by
    apply List.any_eq_true.mpr
    refine ⟨u,mem,?_⟩
    rw [← rem,Nat.mod_mod_of_dvd k (pow_dvd_pow 2 le)]
    exact hit
  rw [empty] at other
  contradiction

/-- Failure of both suggested converse rules, with positive loss
    certified on the same split for a full progression of k. -/
theorem beyond_table {b k : ℕ} (member : b ∈ deeper) (rem : k%2^35 = b) :
    k%32 ≠ 14 ∧ k%32 ≠ 27 ∧ covered k = false ∧ loss (cleared k) 68 38 = 2 ∧
    (places k).card + 2 ≤ k := by
  have h := List.all_eq_true.mp deeper_checked b member
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  have low : k%32=b%32 := by rw [← rem,Nat.mod_mod_of_dvd k (by decide : 32 ∣ 2^35)]
  have eq : loss (segment k k) 68 38 = 2 := (trace_law (by decide) h.2 rem).2
  refine ⟨low ▸ h.1.1.2.1,low ▸ h.1.1.2.2,covered_period rem h.1.2,?_,places_of_gap ?_⟩
  · rw [cleared_loss,eq]
  · exact eq ▸ loss_le (segment k k) (by decide : 68 < 2^38)

end Stripes

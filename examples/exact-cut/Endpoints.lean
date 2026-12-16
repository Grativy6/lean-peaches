import Addresses
import Attempts
import Prices

/-! Compare the endpoint prices with Room A's actual proof, after
specializing its extra reply-error allowance to zero. -/
namespace Mailing
open MissingReply

theorem more_money {r d h u : ℕ} {S : Pool} (ok : wins r S d h)
    (enough : h ≤ u) : wins r S d u := by
  induction r generalizing d h u S with
  | zero => exact ok
  | succ r ih =>
    rcases ok with z|⟨m,len,more⟩
    · exact Or.inl z
    exact Or.inr ⟨m,len.trans enough,fun k w lose =>
      ih (more k w lose) (Nat.sub_le_sub_right enough _)⟩

theorem fixed_match (k e h : ℕ) :
    attempts 1 full (e+1) h ↔
      ∃ xs, OneLoss.fixed (reply (6*k+4)) xs e 0 ∧ xs.length ≤ h := by
  rw [costs_agree,(OneLoss.both_prices k e 0 h).2.2]
  by_cases enough : e+1 ≤ h
  · have eq := last (e+1) (h-(e+1))
    rw [show e+1+(h-(e+1)) = h by omega] at eq
    rw [eq]
    unfold fixedCost gap safe
    omega
  refine iff_of_false (fun win => enough (min_cost win open_full)) ?_
  unfold fixedCost gap
  omega

theorem adaptive_match (k e h : ℕ) :
    (∃ r, attempts (r+1) full (e+1) h) ↔
      OneLoss.can (reply (6*k+4)) h e (OneLoss.start ℕ 0) := by
  rw [(OneLoss.both_prices k e 0 h).2.1]
  constructor
  · rintro ⟨r,win⟩
    rw [costs_agree] at win
    exact lower win
  intro h
  refine ⟨e+1,?_⟩
  rw [costs_agree]
  exact more_money ((adaptive_limit (e+1) e).mpr (by omega)) h

theorem one_pause (e h : ℕ) :
    attempts 2 full (e+1) h ↔ e+1+extra (e+1) ≤ h := by
  rw [costs_agree,two_mailings]

theorem minimum_mailings (e r : ℕ) :
    attempts (r+1) full (e+1) (e+3) ↔ (e+2)/2 ≤ r := by
  rw [costs_agree,adaptive_limit]
  omega

theorem postcard :
    attempts 2 full 3 6 ∧ ¬attempts 2 full 3 5 ∧
    attempts 3 full 3 5 ∧ ¬attempts 1 full 3 9 := by
  have a := one_pause 2 6
  have b := one_pause 2 5
  have c := minimum_mailings 2 2
  have d := (fixed_match 0 2 9).trans (OneLoss.both_prices 0 2 0 9).2.2
  exact ⟨a.mpr (by decide),fun h => (by decide : ¬2+1+extra (2+1) ≤ 5) (b.mp h),
    c.mpr (by decide),fun h => (by decide : ¬2 * fixedCost 2 0 ≤ 9) (d.mp h)⟩

#print axioms fixed_match
#print axioms adaptive_match
#print axioms one_pause
#print axioms minimum_mailings
end Mailing

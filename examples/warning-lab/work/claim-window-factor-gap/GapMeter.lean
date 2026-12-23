import DepthScale
import PrimeCost
import Needed
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {L n H k b Q T : ℕ}

structure Scale (n L H : ℕ) : Prop where
  bits : n<2^L
  tight : 2^L≤2*n
  height : H<2^L
  cover : n≤H*H
  near : H*H≤4*n
  positive : 0<H

theorem use_scale (n : ℕ) (pos : 16≤n) : Scale n (n.log2+1) (n.sqrt+1) := by
  have root := Nat.sqrt_le n
  have big : 1≤n.sqrt := by
    by_contra! bad;rw [Nat.sqrt_lt] at bad;omega
  have sml : n.sqrt+1≤n := by
    by_contra! bad
    nlinarith
  refine ⟨Nat.lt_log2_self,?_,sml.trans_lt Nat.lt_log2_self,
    (Nat.lt_succ_sqrt n).le,?_,Nat.succ_pos _⟩
  · rw [pow_succ];have := Nat.log2_self_le (show n≠0 by omega);omega
  · nlinarith

theorem scale_room (sc : Scale n L H) (k : ℕ) : L*(n/(k+L*H)) ≤ H := by
  apply Nat.le_of_mul_le_mul_right _ sc.positive
  calc
    _ = L*H*(n/(k+L*H)) := by ring
    _ ≤ (k+L*H)*(n/(k+L*H)) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    _ ≤ n := Nat.mul_div_le _ _
    _ ≤ _ := sc.cover

theorem Scale.meter (sc : Scale n L H) (h : Later k n b) (cut : k≤Q)
    (tau : ∀ m≤n, m.divisors.card≤T)
    (cheap : 8*(toll L T * toll L T)≤k) (slice : L*(n/Q)≤H) :
    ∃ a, n.choose k≤2^a ∧ 8*a ≤ 16*Q + 3*k + 40*(L*H) := by
  let D := toll L T
  change 8*(D*D)≤k at cheap
  have rest := charge_bound h cut D sc.cover sc.height ((Nat.div_le_self n Q).trans_lt sc.bits) tau
  have big : H+bill n k b Q D ≤ 5*H + T*(L*(k/(D+1))) := by omega
  have adj := Nat.mul_le_mul_left L big
  rw [mul_add L (5*H),mul_left_comm L 5 H] at adj
  have u : 4*(L*(T*(L*(k/(D+1)))))≤k := last_fee _ _ _
  have := small_triangle D
  exact ⟨_,obstruction h cut D sc.cover sc.bits,by omega⟩

theorem Scale.screen (sc : Scale n L H) (h : Later k n b)
    (tau : ∀ m≤n, m.divisors.card≤T)
    (cheap : 8*(toll L T * toll L T)≤k) :
    ∃ a, n.choose k≤2^a ∧ 8*a ≤ 19*k+56*(L*H) ∧ k≤56*(L*H) := by
  let Q := k+L*H
  have enough : L*(n/Q)≤H := scale_room sc k
  obtain ⟨a,e,u⟩ := sc.meter h (Nat.le_add_right k _) tau cheap enough
  have l := minimum h.large h.past.le e
  exact ⟨a,e,by omega,by omega⟩

end Window.FactorGap

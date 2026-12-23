import StretchBinom
import GapMeter
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {k n L b H T : ℕ}

theorem single_log (L : ℕ) : 2*L^20 ≤ 11^20*2^L := by
  induction L with
  | zero => decide
  | succ L ih =>
    by_cases small : L<32
    · have check : ∀ j : Fin 33, 2*j.val^20≤11^20*2^j.val := by decide +kernel
      exact check ⟨L+1,by omega⟩
    have z := Nat.pow_le_pow_left (by omega : 32*(L+1)≤33*L) 20
    rw [mul_pow,mul_pow] at z
    have a : (L+1)^20 ≤ 2*L^20 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32^20)
      rw [←mul_assoc]
      exact z.trans (Nat.mul_le_mul_right _ (by decide))
    rw [pow_succ 2 L,←mul_assoc];omega

theorem short_budget (sc : Scale n L H) (mass : T^5≤29^5*n) :
    (5*L*T)^4 ≤ 1595^4*n := by
  have u := (single_log L).trans (Nat.mul_le_mul_left _ sc.tight)
  rw [mul_left_comm (11^20) 2] at u
  have v := Nat.le_of_mul_le_mul_left u (by decide : 0<2)
  apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
  calc
    _ = 5^20*L^20*(T^5)^4 := by ring
    _ ≤ 5^20*(11^20*n)*(29^5*n)^4 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ v) (Nat.pow_le_pow_left mass _)
    _ = _ := by ring

theorem Scale.local_price (sc : Scale n L H) (h : Later k n b)
    (tau : ∀ m≤n, m.divisors.card≤T) :
    ∃ a, n.choose k≤2^a ∧ 5*a ≤ 10*k + 5*triangle (5*L*T-1) + 35*(L*H) +
      ((n/k).log2+1)*k := by
  let W := (n/k).log2+1
  let Q := k+L*H
  let D := 5*L*T-1
  have cut : k≤Q := Nat.le_add_right _ _
  have big := h.large
  have small : n/Q<2^W :=
    lt_of_le_of_lt (Nat.div_le_div_left cut (by omega)) Nat.lt_log2_self
  have gap := charge_bound h cut D sc.cover sc.height small tau
  have enough : L*(n/Q)≤H := scale_room sc k
  have pay : 5*(L*(T*(W*(k/(D+1)))))≤W*k := by
    have ad : 5*L*T≤D+1 := by unfold D;omega
    calc
      _ = W*((5*L*T)*(k/(D+1))) := by ring
      _ ≤ W*k := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right _ ad).trans (Nat.mul_div_le ..))
  have cap : H+bill n k b Q D ≤ 5*H+T*(W*(k/(D+1))) := by omega
  have le := Nat.mul_le_mul_left L cap
  rw [mul_add L (5*H),mul_left_comm L 5 H] at le
  refine ⟨_,obstruction h cut D sc.cover sc.bits,?_⟩
  change 5*(2*Q+triangle D+L*(H+bill n k b Q D)) ≤
    10*k+5*triangle D+35*(L*H)+W*k
  unfold Q at *
  omega

theorem Scale.short (sc : Scale n L H) (h : Later k n b)
    (big : 20≤k) (tau : ∀ m≤n, m.divisors.card≤T) :
    k≤3*(5*L*T)^2+42*(L*H) := by
  obtain ⟨a,w,pay⟩ := sc.local_price h tau
  have cut : 2*triangle (5*L*T-1) ≤ (5*L*T)^2 := by
    generalize 5*L*T=z
    rw [triangle,pow_two]
    rcases Nat.eq_zero_or_pos z with rfl|pos
    · decide
    rw [Nat.sub_add_cancel pos]
    exact (Nat.mul_div_le ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  let r := (n/k).log2
  have t : 2^r*k ≤ n := by
    have hi := h.past
    exact (Nat.le_div_iff_mul_le (by omega : 0<k)).mp
      (Nat.log2_self_le (Nat.div_pos (by omega) (by omega : 0<k)).ne')
  by_cases small : r<2
  · have hi := short_floor big h.past.le w
    have hi2 := Nat.mul_le_mul_right k (show (n/k).log2+1≤2 by omega)
    omega
  have hi := wide_floor big (by omega : 2≤r) t w
  unfold r at hi
  have hi2 := Nat.mul_le_mul_right k (show 3≤(n/k).log2+1 by omega)
  omega

end Window.FactorGap

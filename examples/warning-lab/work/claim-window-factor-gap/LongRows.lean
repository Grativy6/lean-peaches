import QuarterCut
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 1024

variable {L H k n b T : ℕ}

theorem long_budget (long : 512≤L) :
    2*(4*29)^20*L^40 ≤ 2^L := by
  induction L,long using Nat.le_induction with
  | base => decide +kernel
  | succ L hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 64*(L+1)≤65*L) 40
    rw [mul_pow,mul_pow] at h
    have a : (L+1)^40 ≤ 2*L^40 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<64^40)
      rw [←mul_assoc]
      exact h.trans (Nat.mul_le_mul_right _ (by decide))
    exact (Nat.mul_le_mul_left _ a).trans (by rw [mul_left_comm,pow_succ' 2 L];omega)

theorem pay_long (sc : Scale n L H) (long : 512≤L) (ct : T^5≤29^5*n) :
    toll L T * toll L T ≤ H := by
  have cheap : (4*29)^20*L^40 ≤ n := by
    have r := (long_budget long).trans sc.tight;omega
  apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
  calc
    _ = 4^20 * L^40 * (T^5)^4 := by unfold toll;ring
    _ ≤ 4^20 * L^40 * (29^5*n)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ct _)
    _ = (4*29)^20 * L^40 * n^4 := by ring
    _ ≤ n*n^4 := Nat.mul_le_mul_right _ cheap
    _ = n^5 := by ring
    _ ≤ (H*H)^5 := Nat.pow_le_pow_left sc.cover _
    _ = _ := by ring

theorem long_size (h : Later k n b) (long : 2^511≤n) : k^2<256*n := by
  have hn := h.past
  have hk := h.large
  have sc := use_scale n (by omega)
  have p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (long.trans_lt sc.bits)
  have ll : 512≤n.log2+1 := by omega
  by_contra! huge
  have root : 16*n.sqrt≤k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow,pow_two n.sqrt]
    exact (Nat.mul_le_mul_left 256 (Nat.sqrt_le n)).trans huge
  have big : 32≤n.sqrt := by
    by_contra! bad;rw [Nat.sqrt_lt] at bad;omega
  obtain ⟨T,ct,tau⟩ := available n
  have low := pay_long sc ll ct
  have s := sc.finish h tau (by omega) ll
  omega

end Window.FactorGap

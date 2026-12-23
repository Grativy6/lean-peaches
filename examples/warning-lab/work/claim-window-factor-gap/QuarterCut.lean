import GapMeter
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {L H k n b T : ℕ}

theorem enough_places (i : ℕ) (large : 16 ≤ i) : 224*(32*i+31)≤2^(i+2) := by
  induction i,large using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show i+1+2=i+2+1 by omega,pow_succ];omega

/-- The first bound on k from the hit forces a much larger ratio n/k. -/
theorem Scale.wide (sc : Scale n L H) (long : 512≤L) (cap : k≤56*(L*H)) :
    2^(29*L/64+3)*k≤n := by
  let t := 29*L/64+3
  let i := L/32
  have step : 224*L≤2^(i+2) := le_trans (by unfold i;omega : 224*L≤224*(32*i+31))
    (enough_places i (by unfold i;omega))
  have enter : 2^(t+(i+2))≤H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    have e : (t+(i+2))*2+1≤L := by unfold t i;omega
    have f := (Nat.pow_le_pow_right (by decide : 0<2) e).trans sc.tight
    rw [pow_succ,pow_mul] at f
    rw [pow_two H]
    exact le_trans (by omega) sc.cover
  have r : 2^t*(224*L)≤H := by
    rw [pow_add] at enter
    exact (Nat.mul_le_mul_left _ step).trans enter
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
  calc
    _ ≤ 4*(2^t*(56*(L*H))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
    _ = 2^t*(224*L)*H := by ring
    _ ≤ H*H := Nat.mul_le_mul_right _ r
    _ ≤ _ := sc.near

theorem Scale.finish (sc : Scale n L H) (h : Later k n b)
    (tau : ∀ m≤n, m.divisors.card≤T) (cheap : 8*(toll L T*toll L T)≤k)
    (long : 512≤L) : 33*k<512*H := by
  obtain ⟨a,e,le,cap⟩ := sc.screen h tau cheap
  have floor := distant (sc.wide long cap) e
  by_contra! head
  have big := h.large
  have pay := Nat.mul_le_mul_left L head
  rw [mul_left_comm L 512,mul_left_comm L 33] at pay
  have delta : 512*(29*L/64+3) ≥ 231*L+1217 := by omega
  have h1 := Nat.mul_le_mul_right k delta
  rw [add_mul,mul_assoc 231,mul_assoc 512] at h1
  omega

end Window.FactorGap

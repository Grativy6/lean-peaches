import Unsustainable
import FixedTarget
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

variable {k n b s : ℕ}

def startAt (s : ℕ) := 1024*(s+8)

theorem bracket_window (large : 2^startAt s≤k) :
    ∃ u, s≤u ∧ breadth u^1024≤k ∧ k<(2*breadth u)^1024 := by
  have pk := (Nat.two_pow_pos _).trans_le large
  have e : startAt s<k.log2+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (large.trans_lt Nat.lt_log2_self)
  unfold startAt at e
  let u := k.log2/1024-8
  refine ⟨u,by unfold u;omega,?_,?_⟩
  · rw [breadth,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by unfold u;omega :
      (u+8)*1024≤k.log2)).trans (Nat.log2_self_le pk.ne')
  · rw [breadth,←pow_succ',←pow_mul]
    exact Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold u;omega))

theorem clock_threshold (large : 2^startAt s≤k) (ok : Later k n b) :
    (2^s*k)^2≤n := by
  obtain ⟨u,le,lo,hi⟩ := bracket_window large
  have big : 2^511≤k := (Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold startAt;omega : 511≤startAt s)).trans large
  have past := ok.past
  have prior := long_size ok (by omega)
  by_contra! bad
  have box := bad.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_right k
    (Nat.pow_le_pow_right (by decide) le)) 2)
  exact Run.impossible (s:=u) ⟨lo,hi,box,prior,past⟩ ok

theorem witness (large : 2^startAt s≤k) (past : 3*k<n) (small : n<(2^s*k)^2)
    (room : b+n/k<n) :
    ∃ p : ℕ, p.Prime ∧ k<p ∧ p∣n.choose k ∧ n%p<k ∧ ¬2^b≡2^(n%p) [MOD p] := by
  by_contra! none
  have wide : 2^4≤k := (Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold startAt;omega : 4≤startAt s)).trans large
  exact small.not_ge (clock_threshold (b:=b) large
    ⟨wide,past,room,fun p hp gt dv => none p hp gt dv (small_remainder hp gt dv)⟩)

theorem at_scale (large : 2^startAt s≤k) (hit : Extra n k) (late : n≠2*k+1) :
    (2^s*k)^2≤n := by
  have wide : 2^4≤k := (Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold startAt;omega : 4≤startAt s)).trans large
  have past := (after_halfway k n (by omega) hit).resolve_left late
  obtain ⟨_,b,eq⟩ := (power_iff ..).mp hit
  exact clock_threshold large (Later.of_power wide (by omega) eq)

theorem fixed_window (s k n : ℕ) (large : 2^startAt s≤k) (small : n<4^s*k^2) :
    Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway k⟩
  by_contra no
  have v := at_scale large hit no
  rw [mul_pow,←pow_mul,mul_comm s,pow_mul] at v
  exact small.not_ge v

theorem big_multiplier (t k n : ℕ) (wide : 2^startAt (level t)≤k)
    (small : n≤t*k^2) : Extra n k ↔ n=2*k+1 :=
  fixed_window (level t) k n wide
    (small.trans_lt (Nat.mul_lt_mul_of_pos_right (enough_levels t)
      (pow_pos ((Nat.two_pow_pos _).trans_le wide) _)))

theorem seventeen_again (k n : ℕ) (wide : 11264<k.log2+1) (small : n≤17*k^2) :
    Extra n k ↔ n=2*k+1 := by
  have pos : k≠0 := by intro z;rw [z] at wide;contradiction
  apply big_multiplier 17 k n _ small
  have fix : startAt (level 17)=11264 := by decide
  exact (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : startAt (level 17)≤k.log2)).trans (Nat.log2_self_le pos)

end Window.PowerGap

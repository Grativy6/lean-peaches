import NextAddress

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

theorem with_pole (A k i : ℕ) (pos : 0 < i) :
    moment A k i=∑ j ∈ range (k+1), (w k j:ℚ)/((A:ℚ)-j)^i := by
  · unfold moment
    by_cases low : A ≤ k
    · rw [← add_sum_erase _ _ (mem_range_succ_iff.mpr low)]
      simp [zero_pow pos.ne']
    rw [erase_eq_of_notMem (by simpa using low : A ∉ range (k+1))]

theorem Prefix.taylor (p : Prefix A a n) (k : ℕ) :
    High (moment (A+2^n) k 1 - moment A k 1 + 2^n*moment A k 2) ((n:ℤ)+3) := by
  simp only [with_pole _ _ 1 (by decide),with_pole _ _ 2 (by decide),pow_one,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact High.sum (fun j h => p.error (mem_range_succ_iff.mp h))

theorem Prefix.jumped (p : Prefix A a n) (bit : r < 2) (rem : k%2^19=start a r) :
    Exact (moment (A+2^n) k 1-moment A k 1) ((n:ℤ)+rate a r) := by
  have top := p.info bit
  have power : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  have fee := power.mul ((p.both bit).2 k rem)
  have neg : Exact (-(2^n*moment A k 2)) ((n:ℤ)+rate a r) :=
    ⟨neg_ne_zero.mpr fee.ne,by rw [padicValRat.neg,fee.eq]⟩
  have result := neg.add ((p.taylor k).of_le (by omega))
  rwa [add_comm,add_neg_cancel_right] at result

theorem Prefix.extra (p : Prefix A a n) : 2*n+16 ≤ A := by
  have bound := p.limits
  have t := Nat.mul_le_pow (by decide : (2:ℕ)≠1) (n-1)
  rcases eq_or_lt_of_le p.old with eq|le
  · omega
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 40 ≤ n-1)
  rw [show 2^n=2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at bound
  omega

theorem Prefix.next (p : Prefix A a n) : Prefix (A+2^n) a (n+1) :=
  ⟨by have := p.old;omega,p.base,by rw [head_step p.old,p.eq]⟩

def shared (a r n : ℕ) := if r=0 then (if a=138 then n+4 else n+1) else n

theorem Prefix.comparison (p : Prefix A a n) (bit : r < 2)
    (atX : x%2^19=start a r) (atY : y%2^19=start a r)
    (old : High (moment A x 1) ((n:ℤ)+3))
    (new : High (moment (A+2^n) y 1) ((n:ℤ)+3)) :
    x%2^(shared a r n)=y%2^(shared a r n) ∧
      x%2^(shared a r n+1)≠y%2^(shared a r n+1) := by
  have bounds := p.info bit
  have early := p.old
  have top := p.jumped bit atX
  have change := top.add (old.of_le (by omega))
  rw [sub_add_cancel] at change
  have diff := change.add (new.neg.of_le (by omega))
  rw [← sub_eq_add_neg] at diff
  have parity := parity_of_mod (by decide : 1 ≤ 19) (atY.trans atX.symm)
  have pos : 1 ≤ shared a r n := by unfold shared;split_ifs <;> omega
  have bill : (shared a r n:ℤ)=(n:ℤ)+rate a r+2 := by
    unfold shared rate
    split_ifs <;> omega
  have h := (p.next.dominant.precision parity pos).mp (diff.high.of_le (by omega))
  refine ⟨h.symm,fun eq => ?_⟩
  have := diff.le ((p.next.dominant.precision parity
    (by omega : 1 ≤ shared a r n+1)).mpr eq.symm)
  omega

variable {C' D' W' : ℕ}

/-- Appending a leading one preserves exactly n, n+1 or n+4
    allowance bits. The first disagreement is forced. -/
theorem neighbours (p : Prefix A a n) (bit : r < 2)
    (left : Row A (start a r) (rate a r) x C D W)
    (right : Row (A+2^n) (start a r) (rate a r) y C' D' W') :
    shared a r n < W ∧ shared a r n < W' ∧
    x%2^(shared a r n)=y%2^(shared a r n) ∧
      x%2^(shared a r n+1)≠y%2^(shared a r n+1) := by
  have big := p.extra
  have l := left.toChoice.prices
  have u := right.toChoice.prices
  have := left.toChoice.large
  have := right.toChoice.large
  have := Nat.two_pow_pos n
  have known := p.info bit
  have bound : shared a r n ≤ n+4 := by unfold shared;split_ifs <;> omega
  exact ⟨by omega,by omega,p.comparison bit left.same right.same
    (left.high.of_le (by omega)) (right.high.of_le (by omega))⟩

end Stripes.Lifted

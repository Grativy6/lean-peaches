import MovingScale
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 8192

variable {L k n u : ℕ}

def Exceeds (k n c : ℕ) := k^242*(n.log2+1) < (2^c*n)^121

theorem scale_up {c d : ℕ} (h : Exceeds k n c) (le : c≤d) : Exceeds k n d :=
  h.trans_le (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)) _)

theorem from_ratio (pos : 0<k) (small : k^2≤2^u*n) (width : n.log2+1<2^L)
    {c : ℕ} (ok : u*121+L≤c*121) : Exceeds k n c := by
  unfold Exceeds
  calc
    _ = (k^2)^121*(n.log2+1) := by rw [←pow_mul]
    _ < (2^u*n)^121*2^L := lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left width (by positivity))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _))
    _ = 2^(u*121+L)*n^121 := by rw [mul_pow,←pow_mul,pow_add];ring
    _ ≤ _ := by
      rw [mul_pow,←pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ok)

theorem bracket (large : 2^1928≤L) :
    ∃ s : ℕ, onset s≤L ∧ L<2^(2170+242*s) := by
  have ge : 1928≤L.log2 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (large.trans_lt Nat.lt_log2_self)
    omega
  let s := (L.log2-1928)/242
  refine ⟨s,?_,?_⟩
  · have h : budgetBits s≤L.log2 := by unfold budgetBits s;omega
    exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.log2_self_le (by omega))
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold s;omega))

theorem growing_rate (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (large : 2^1928≤n.log2+1) : Exceeds k n 18 := by
  obtain ⟨s,tall,more⟩ := bracket large
  have e := moving pos hit later tall
  unfold Exceeds
  calc
    _ < k^242 * 2^(2170+242*s) :=
      Nat.mul_lt_mul_of_pos_left more (by positivity)
    _ = 2^2170*((2^s*k)^2)^121 := by
      rw [pow_add,mul_comm 242 s,pow_mul,←pow_mul (2^s*k),mul_pow];ring
    _ ≤ 2^(18*121)*n^121 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
        (Nat.pow_le_pow_left e _)
    _ = _ := by rw [mul_pow,pow_mul]

theorem long_rate (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (large : 512≤n.log2+1) : Exceeds k n 24 := by
  by_cases big : 2^1928≤n.log2+1
  · exact scale_up (growing_rate pos hit later big) (by decide)
  have high : 2^511≤n :=
    (Nat.pow_le_pow_right (by decide) (by omega : 511≤n.log2)).trans
      (Nat.log2_self_le (by intro z;subst n;contradiction))
  exact from_ratio pos (u:=8) (later_long pos hit later high).le
      (Nat.lt_of_not_ge big) (by decide)

theorem every_row (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1) :
    k^242*(n.log2+1)<(2^47*n)^121 := by
  by_cases long : 512≤n.log2+1
  · exact scale_up (long_rate pos hit later long) (by decide)
  exact from_ratio pos ((alternative pos hit).resolve_left later).2.le
    (show n.log2+1<2^9 by omega) (by decide)

theorem row_test (pos : 0<k)
    (le : (2^47*n)^121≤k^242*(n.log2+1)) :
    Extra n k ↔ n=2*k+1 := by
  exact ⟨fun hit => Classical.byContradiction fun late => le.not_gt (every_row pos hit late),
    fun fit => fit.symm ▸ halfway k⟩

end Window.Beyond

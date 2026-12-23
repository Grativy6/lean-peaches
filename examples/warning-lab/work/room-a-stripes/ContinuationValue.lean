import MomentTests
import ValueCover

noncomputable section
namespace Stripes.Continue
open Center Density Frequency Moments Finset Polynomial

variable {a k d N y : ℕ}

/-- At the odd inputs y the term from sample a can be kept separate.
    A single cutoff works for both child evaluations. -/
def regular (k a d N y : ℕ) : ℚ :=
  ∑ i ∈ Moments.outside a N, (w k i:ℚ)/((a:ℚ)+2^d*y-i)

def read (k a d N y : ℕ) : ℚ := (w k a:ℚ)/y+2^d*regular k a d N y

theorem fixed (k a d N y : ℕ) : regular k a d N y=regular k a d (min k N) y := by
  have sub : Moments.outside a (min k N) ⊆ Moments.outside a N :=
    erase_subset_erase _ (range_mono (by omega))
  symm
  apply sum_subset sub
  intro i mem skip
  obtain ⟨diff,lt⟩ := mem_erase.mp mem
  have above : k < i := by
    by_contra! bad
    exact skip (mem_erase.mpr ⟨diff,mem_range_succ_iff.mpr (by
      have := mem_range_succ_iff.mp lt;omega)⟩)
  simp [w,Nat.choose_eq_zero_of_lt above]

theorem eval_disk (P : ℤ[X]) (a d y : ℕ) :
    (onDisk a d P).eval (y:ℤ)=P.eval ((a+2^d*y:ℕ):ℤ) := by
  simp [onDisk,eval_comp]

theorem factor (low : a ≤ min k N) (small : N < 2^d) (pos : 0 < y) :
    (((onDisk a d (segment k (min k N))).eval (y:ℤ):ℤ):ℚ) =
      ((((rest a d (min k N)).eval (y:ℤ):ℤ):ℚ)*y)*read k a d N y := by
  have upper := Nat.le_mul_of_pos_right (2^d) pos
  have bound : min k N < a+2^d*y := by omega
  have base := congrArg (eval (y:ℤ)) (rest_eq low d)
  rw [eval_disk,eval_mul,eval_mul,eval_C,eval_X] at base
  rw [eval_disk,← scaled _ _ _ bound,base,
    ← add_sum_erase _ _ (mem_range_succ_iff.mpr low),read,fixed,regular,Moments.outside]
  push_cast
  rw [add_sub_cancel_left]
  generalize (∑ i ∈ (range (min k N+1)).erase a,
    (w k i:ℚ)/((a:ℚ)+2^d*y-i))=S
  field_simp

theorem odd_price (odd : Odd y) : Exact (y:ℚ) 0 := by
  have unit : ¬2 ∣ y := by obtain ⟨v,hv⟩ := odd;omega
  exact ⟨by exact_mod_cast (by omega : y≠0),by
    rw [nat_cost,Nat.factorization_eq_zero_of_not_dvd unit,Nat.cast_zero]⟩

theorem evaluation {s : ℕ} (low : a ≤ min k N) (small : N < 2^d)
    (unit : Layer (rest a d (min k N)) s 0) (odd : Odd y) (u : ℕ) :
    (2:ℤ)^(s+u) ∣ (onDisk a d (segment k (min k N))).eval (y:ℤ) ↔
      High (read k a d N y) u := by
  have p := (odd_price odd).ne
  have pos : 0 < y := by exact Nat.pos_of_ne_zero (by exact_mod_cast p)
  have first : Exact (((rest a d (min k N)).eval (y:ℤ):ℤ):ℚ) s :=
    visible (high_int.mpr (unit_eval unit y).lower)
      (by rw [show (s:ℤ)+1=((s+1:ℕ):ℤ) by omega,high_int];exact (unit_eval unit y).upper)
  rw [← high_int,factor low small pos,mul_scale (first.mul (odd_price odd)),Nat.cast_add]
  ring_nf

theorem two_more (old : 5 ≤ d) : tri (d+2) < 2^d := by
  induction d,old using Nat.le_induction with
  | base => decide
  | succ j le ih =>
    have more := tri_mono (by omega : 5 ≤ j+1)
    have start : tri 5=15 := by decide
    have enough : j+3 ≤ tri (j+2) := by
      rw [tri_next (j+1)];omega
    rw [show j+1+2=j+2+1 by omega,tri_next (j+2),pow_succ]
    omega

end Stripes.Continue

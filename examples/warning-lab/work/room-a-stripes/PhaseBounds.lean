import PositivePhase
import SquareCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Stripes.Phase
open Finset Real

def angles (n : ℕ) (z : ℂ) := ∑ j ∈ range n, (z-j).arg
def phase (k : ℕ) (z : ℂ) := angles (k+1) z + (G k z).arg - L*z.im

theorem arg_cont {Y : Type*} [TopologicalSpace Y] {u : Y → ℂ} (cont : Continuous u)
    (im : ∀ x, 0 < (u x).im) : Continuous (fun x => (u x).arg) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr (im x).ne'))).comp
      cont.continuousAt

theorem phase_cont {k : ℕ} (hk : 0 < k) {z : Box → ℂ} (cont : Continuous z)
    (real : ∀ p, (z p).re ≤ 2*k) (im : ∀ p, 0 < (z p).im) :
    Continuous (fun p => phase k (z p)) := by
  have linear (j : ℕ) : Continuous (fun p => (z p-j).arg) := by
    apply arg_cont (u:=fun p => z p-j) (by fun_prop)
    intro p
    simpa using im p
  have g : Continuous (fun p => (G k (z p)).arg) :=
    arg_cont ((continuous_G k).comp cont) (fun p => upper_G hk (real p) (im p))
  unfold phase angles
  exact ((continuous_finsetSum _ (fun j _ => linear j)).add g).sub
    (continuous_const.mul (Complex.continuous_im.comp cont))

theorem arctan_arg {z : ℂ} (pos : 0 < z.re) : z.arg = arctan (z.im/z.re) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl pos))
  rw [← Complex.tan_arg,arctan_tan lo hi]

theorem harmonic_slice {x : ℝ} (big : 1 < x) :
    1/x ≤ Real.log x - Real.log (x-1) := by
  have pos : 0 < x := by linarith
  have p : 0 < x-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos p pos)
  rw [Real.log_div p.ne' pos.ne',sub_div,div_self pos.ne'] at h
  linarith

/-- Bound all but the last factor by a telescoping logarithm. -/
theorem harmonic_angles {k : ℕ} (hk : 0 < k) {z : ℂ}
    (eq : z.re = 2*k) (pos : 0 < z.im) :
    angles k z ≤ z.im*L := by
  let f (j : ℕ) := Real.log (2*(k:ℝ)-j)
  have bound (j : ℕ) (lt : j < k) :
      (z-j).arg ≤ z.im*(f j - f (j+1)) := by
    have jle : (j:ℝ)+1 ≤ k := by exact_mod_cast lt
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    have big : 1 < (z-j).re := by simp only [Complex.sub_re,Complex.natCast_re,eq];linarith
    have h : 0 < (z-j).re := by linarith
    rw [arctan_arg h,Complex.sub_im,Complex.natCast_im,sub_zero]
    apply (Real.arctan_le_self (div_nonneg pos.le h.le)).trans
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ pos.le
    apply (harmonic_slice big).trans
    simp only [f,Complex.sub_re,Complex.natCast_re,eq,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
    exact le_rfl
  apply (sum_le_sum (fun i hi => bound i (mem_range.mp hi))).trans
  rw [← mul_sum,sum_range_sub']
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have endEq : f 0 - f k = L := by
    unfold f L
    rw [Nat.cast_zero,sub_zero,show 2*(k:ℝ)-k=k by ring,
      Real.log_mul (by norm_num) kp.ne',add_sub_cancel_right]
  rw [endEq]

theorem right_angle {k : ℕ} (hk : 0 < k) {z : ℂ}
    (eq : z.re = 2*k) (pos : 0 < z.im) :
    phase k z < 2*π := by
  have h := harmonic_angles hk eq pos
  have last : 0 < (z-k).re := by
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [Complex.sub_re,Complex.natCast_re,eq]
    linarith
  have small := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl last))).2
  rw [phase,angles,sum_range_succ]
  unfold angles at h
  linarith [Complex.arg_le_pi (G k z),Real.pi_pos]

theorem arg_near_pi {δ : ℝ} (hd : 0 < δ) {z : ℂ}
    (left : z.re ≤ -δ) (pos : 0 < z.im) (j : ℕ) :
    π-z.im/δ ≤ (z-j).arg := by
  have neg : δ ≤ (-(z-j)).re := by
    simp only [Complex.neg_re,Complex.sub_re,Complex.natCast_re]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have p : 0 < (z-j).im := by simpa using pos
  have arg := Complex.arg_neg_eq_arg_sub_pi_of_im_pos p
  rw [arctan_arg (hd.trans_le neg),Complex.neg_im,Complex.sub_im,Complex.natCast_im,
    sub_zero] at arg
  have bound := Real.self_le_arctan (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le)
    (hd.trans_le neg).le)
  rw [neg_div] at arg bound
  linarith [div_le_div_of_nonneg_left pos.le hd neg]

theorem left_angle {k : ℕ} (hk : 0 < k) {δ : ℝ} (hd : 0 < δ) {z : ℂ}
    (left : z.re ≤ -δ) (pos : 0 < z.im)
    (small : (k+1)* (z.im/δ) + L*z.im < π) :
    k*π < phase k z := by
  have high : z.re ≤ 2*k := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have g := Complex.arg_nonneg_iff.mpr (upper_G hk high pos).le
  have bound := sum_le_sum (s:=range (k+1)) (fun j _ => arg_near_pi hd left pos j)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at bound
  unfold phase angles
  linarith

end Stripes.Phase

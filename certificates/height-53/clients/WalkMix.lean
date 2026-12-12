import clients.WalkMeasurement

/-! The two coordinates are the smaller walk held constant for b
addresses and the unscaled walk. Any real signed combination is allowed. -/
noncomputable section
namespace CleanPeaches.WalkScale
open Smoothed Pulse Complex Finset

def row (b : ℕ) (x y : ℝ) (i : ℕ) := x*walk (i/b) + y*walk i

def multiplier (s : ℂ) (b : ℕ) (x y : ℝ) := (x:ℂ)+(y:ℂ)*(b:ℂ)^s

theorem sum_row {b : ℕ} (bp : 0 < b) (x y : ℝ) (s : ℂ) (N : ℕ) :
    value s (b*N) (row b x y) =
      (x:ℂ)*value s N walk + (y:ℂ)*value s (b*N) walk := by
  rw [← duplicate bp s N walk,value,value,value,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold row
  push_cast
  ring

def target (s : ℂ) (N : ℕ) := (N:ℂ)^s * mainTerm s + s*(s+1)*value s N walk

theorem linked {b : ℕ} (bp : 0 < b) (x y : ℝ) (s : ℂ) (N : ℕ) :
    multiplier s b x y * (N:ℂ)^s * mainTerm s + s*(s+1)*value s (b*N) (row b x y) =
      (x:ℂ)*target s N + (y:ℂ)*target s (b*N) := by
  have eq : ((↑(b*N:ℕ)):ℂ)^s = (b:ℂ)^s * (N:ℂ)^s := by
    rw [Nat.cast_mul,← ofReal_natCast,ofReal_mul_cpow (by positivity)]
  rw [sum_row bp,target,target,eq,multiplier]
  ring

theorem estimate {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (hz : riemannZeta s = 0)
    {b N : ℕ} (bp : 0 < b) (large : 2 ≤ N) {x y : ℝ} (unit : |x|+|y| = 1) :
    ‖multiplier s b x y * (N:ℂ)^s * mainTerm s + s*(s+1)*value s (b*N) (row b x y)‖
       ≤ bias s := by
  have late := large.trans (Nat.le_mul_of_pos_left N bp)
  rw [linked bp]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left (measure p off hz large) (abs_nonneg x))
    (mul_le_mul_of_nonneg_left (measure p off hz late) (abs_nonneg y))).trans_eq
      (by rw [←add_mul,unit,one_mul])

def factor (s : ℂ) := ‖s*(s+1)‖ * (1+‖s‖)

theorem needed {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (hz : riemannZeta s = 0)
    {b N : ℕ} (bp : 0 < b) (large : 2 ≤ N) {x y : ℝ} (unit : |x|+|y| = 1) :
    ‖multiplier s b x y‖ * ‖mainTerm s‖ * (N:ℝ)^s.re ≤
       bias s + factor s * mass (row b x y) (b*N) := by
  have off : s ≠ 1 := by rintro rfl;simp at small
  have np : 0 < N := by omega
  have z : row b x y 0 = 0 := by simp [row,zero]
  let A := multiplier s b x y * (N:ℂ)^s * mainTerm s
  let B := s*(s+1)*value s (b*N) (row b x y)
  have h : ‖A‖ ≤ ‖A+B‖+‖B‖ := by simpa using norm_sub_le (A+B) B
  have t := h.trans (add_le_add_left (estimate p off hz bp large unit) _)
  unfold A B at t
  rw [norm_mul,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by positivity),
    norm_mul,mul_right_comm] at t
  rw [factor,mul_assoc ‖s*(s+1)‖]
  exact t.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (bound p small.le (Nat.mul_pos bp np) z) (norm_nonneg _)) _)

end CleanPeaches.WalkScale

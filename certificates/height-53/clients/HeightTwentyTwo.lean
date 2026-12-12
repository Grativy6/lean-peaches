import clients.PairedAbel
import clients.HeightTen
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! The same nine labels that exclude low zeros now test a symmetric
pair. The separation is strictly positive only for a zero off the line. -/
namespace CleanPeaches.HeightTwentyTwo
open Finset Horizontal HeightTen Complex
open scoped ComplexConjugate

def tick (k : ℕ) :=
  10000000000 * FiniteRadius.gap (positive k) (negative k) *
    (FiniteRadius.gap 16 (k+1) + 1) / (4*1260*k*(k+1)*(k+2)) + 1

def tally : ℕ → ℕ
  | 0 => 0
  | k+1 => tally k + tick (k+1)

theorem tally_sum (n : ℕ) : tally n = ∑ i ∈ range n, tick (i+1) := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

theorem unit (k : ℕ) (pos : 0 < k) :
    10000000000 * (|(cumulative k:ℝ)| * rate 4 k) ≤ (tick k : ℝ) := by
  have h := Nat.lt_mul_div_succ
    (10000000000 * FiniteRadius.gap (positive k) (negative k) *
      (FiniteRadius.gap 16 (k+1) + 1)) (by positivity : 0 < 4*1260*k*(k+1)*(k+2))
  have q : (10000000000:ℝ) * FiniteRadius.gap (positive k) (negative k) *
      ((FiniteRadius.gap 16 (k+1):ℝ) + 1) ≤ (4*1260*(k:ℝ)*(k+1)*(k+2)) * (tick k:ℝ) := by
    unfold tick
    exact_mod_cast h.le
  have eq : |(4:ℝ)^2 - ((k:ℝ)+1)| = (FiniteRadius.gap 16 (k+1):ℝ) := by
    simpa only [Nat.cast_ofNat,Nat.cast_add_one,show (4:ℝ)^2 = 16 by norm_num] using
      AbelCounter.gap_eq 16 (k+1)
  rw [cumulative,AbelCounter.primitive_abs,rate,eq,Nat.cast_ofNat]
  field_simp
  linarith only [q]

theorem charge_le {n t : ℕ} (eq : tally n = t) :
    charge cumulative 4 n ≤ (t:ℝ)/10000000000 := by
  rw [← eq,tally_sum,Nat.cast_sum,le_div_iff₀' (by norm_num : (0:ℝ) < 10000000000)]
  unfold charge
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [Nat.cast_add_one] using unit (i+1) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem counted : tally 2048 = 46248606 := by decide +kernel

attribute [local irreducible] CleanPeaches.Horizontal.charge

private theorem margin {x : ℝ} (h : x ≤ ((46248606:ℕ):ℝ) / 10000000000) :
    x + (3/4)/(((2048:ℕ):ℝ)+1) < 1/200 := by
  norm_num at h ⊢
  linarith only [h]

theorem cost : charge cumulative 4 2048 + (3/4)/(((2048:ℕ):ℝ)+1) < 1/200 :=
  margin (charge_le counted)

private theorem product (z : ℂ) (a : 1/2 < z.re) (b : z.re < 1)
    (h : |z.im| ≤ 22) : ‖z*(z+1)‖ < 500 := by
  have im2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have h1 : ‖z‖^2 ≤ 485 := by
    rw [Complex.sq_norm,normSq_apply]
    nlinarith only [im2,sq_le_sq' (show -1 ≤ z.re by linarith) b.le]
  have h2 : ‖z+1‖^2 ≤ 488 := by
    rw [Complex.sq_norm,normSq_apply,add_re,add_im,one_re,one_im]
    nlinarith only [im2,sq_le_sq' (show -2 ≤ z.re+1 by linarith) (show z.re+1 ≤ 2 by linarith)]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 500)).mp
  rw [norm_mul,mul_pow]
  exact (mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)).trans_lt (by norm_num)

private theorem paid {x y : ℝ} (nn : 0 ≤ x) (upper : x < 500) (fee : y < 1/200) :
    x*y < 5/2 := by
  linarith only [upper,mul_le_mul_of_nonneg_left fee.le nn]

theorem right {s : ℂ} (high : 1/2 < s.re) (height : |s.im| ≤ 22) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h|small
  · exact riemannZeta_ne_zero_of_one_le_re h
  have off : s ≠ 1 := by rintro rfl; simp at small
  rcases le_or_gt (10:ℝ) |s.im| with large|low
  · intro zero
    let u := conj (1-s)
    have re : u.re = 1-s.re := by simp [u]
    have im : u.im = s.im := by simp [u]
    have uoff : u ≠ 1 := by
      intro h
      rw [h,one_re] at re
      linarith
    have hz : completedRiemannZeta s = 0 := by
      have nz : s ≠ 0 := ne_zero_of_re_pos (by linarith)
      have gamma : s.Gammaℝ ≠ 0 := by
        intro g
        obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp g
        rw [hn,neg_re,two_mul,add_re,natCast_re] at high
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      rw [riemannZeta_def_of_ne_zero nz,div_eq_zero_iff] at zero
      exact zero.resolve_right gamma
    have hu : riemannZeta u = 0 := by
      rw [show u = conj (1-s) from rfl,riemannZeta_conj,
        riemannZeta_def_of_ne_zero (sub_ne_zero.mpr off.symm),
        completedRiemannZeta_one_sub,hz,zero_div,map_zero]
    have gap : s-u = ((2*s.re-1:ℝ):ℂ) := by
      apply Complex.ext
      · rw [sub_re,ofReal_re,re];ring
      · rw [sub_im,ofReal_im,im,sub_self]
    exact Horizontal.exclude (by linarith : 0 < s.re) (by linarith : 0 < u.re)
      (by linarith) im.symm gap (by linarith) (by linarith) off uoff zero hu
      fits_primitive HeightTen.cap (by norm_num : (4:ℝ)^2 ≤ ((2048:ℕ):ℝ))
      large (paid (norm_nonneg _) (product s high small height) cost)
  exact HeightTen.right_half high.le off low.le

/-- The stock RH conclusion, restricted only in height. No assumption is
made that a zero exists in this range. -/
theorem restricted (s : ℂ) (zero : riemannZeta s = 0)
    (nontrivial : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) (off : s ≠ 1) (height : |s.im| ≤ 22) :
    s.re = 1/2 := by
  rcases lt_trichotomy s.re (1/2) with left|eq|high
  · exfalso
    have nz : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at zero
      norm_num at zero
    have gamma : s.Gammaℝ ≠ 0 := by
      intro h
      obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
      cases n with
      | zero => exact nz (by simpa using hn)
      | succ n =>
        apply nontrivial ⟨n,?_⟩
        push_cast at hn
        linear_combination hn
    have completed : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero nz,div_eq_zero_iff] at zero
      exact zero.resolve_right gamma
    have reflect : 1/2 < (1-s).re := by rw [sub_re,one_re];linarith
    have low : |(1-s).im| ≤ 22 := by simpa using height
    apply right reflect low
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr off.symm), completedRiemannZeta_one_sub,
      completed,zero_div]
  · exact eq
  · exact (right high height zero).elim

end CleanPeaches.HeightTwentyTwo

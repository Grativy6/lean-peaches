import clients.Separation
import clients.SignedAbel

/-! Compare two roots of equal height against one bounded partial sum.
All constants are independent of their horizontal separation. -/
noncomputable section
namespace CleanPeaches.Horizontal
open Finset Filter PowerDifference SignedAbel
open scoped Topology

def charge (P : ℕ → ℚ) (a : ℝ) (N : ℕ) :=
  ∑ i ∈ range N, |(P (i+1):ℝ)| * rate a ((i:ℝ)+1)

theorem charge_bound {P : ℕ → ℚ} {a B : ℝ} {T : ℕ} (ap : 0 < a)
    (cap : ∀ n, |(P n:ℝ)| ≤ B) (large : a^2 ≤ T) {N : ℕ} (le : T ≤ N) :
    charge P a N ≤ charge P a T + (B/a)/((T:ℝ)+1) := by
  have nn := (abs_nonneg _).trans (cap 0)
  have monotone : charge P a N + (B/a)/((N:ℝ)+1) ≤
      charge P a T + (B/a)/((T:ℝ)+1) := by
    induction N,le using Nat.le_induction with
    | base => exact le_rfl
    | succ n ln ih =>
      have pos : 0 < (n:ℝ)+1 := by positivity
      have upper : rate a ((n:ℝ)+1) ≤ 1/(a*(n+1)*(n+1+1)) := by
        have aa : a^2 ≤ (n:ℝ) := large.trans (Nat.cast_le.mpr ln)
        unfold rate
        rw [abs_of_nonpos (by linarith : a^2 - ((n:ℝ)+1+1) ≤ 0)]
        apply (div_le_div_of_nonneg_right (by linarith only [sq_nonneg a] :
          -(a^2 - ((n:ℝ)+1+1))+1 ≤ (n:ℝ)+1+2) (by positivity)).trans_eq
        field_simp
      have step : |(P (n+1):ℝ)| * rate a ((n:ℝ)+1) ≤
          (B/a)/((n:ℝ)+1) - (B/a)/(((n+1:ℕ):ℝ)+1) := by
        apply (mul_le_mul (cap _) upper (by unfold rate; positivity) nn).trans_eq
        rw [Nat.cast_add_one]
        field_simp
        ring
      unfold charge at *
      rw [sum_range_succ]
      linarith only [step,ih]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (B/a)/((N:ℝ)+1))).trans monotone

theorem finite {s u : ℂ} {a r : ℝ}
    (p : 0 < s.re) (q : 0 < u.re) (common : ((s+u)/2).re = 1/2)
    (gap : s-u = (r:ℂ)) (lo : 0 ≤ r) (hi : r ≤ 1) (ap : 0 < a)
    (P : ℕ → ℚ) (N : ℕ) :
    ‖normalize s a r * weightedSum s P N - normalize u a (-r) * weightedSum u P N‖ ≤
      r * charge P a N := by
  unfold weightedSum charge
  rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (normalize s a r),mul_left_comm (normalize u a (-r)),
    ← mul_sub,norm_mul,Complex.norm_ratCast,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left
    (horizontal_bound p q common gap lo hi ap (by positivity)) (abs_nonneg _)

theorem necessary {s u : ℂ} {a r B : ℝ} {T : ℕ}
    (p : 0 < s.re) (q : 0 < u.re) (common : ((s+u)/2).re = 1/2)
    (gap : s-u = (r:ℂ)) (lo : 0 ≤ r) (hi : r ≤ 1)
    (off : s ≠ 1) (off' : u ≠ 1) (zero : riemannZeta s = 0) (other : riemannZeta u = 0)
    {row : ResidueRow} {P : ℕ → ℚ} (rule : Prefix row P) (cap : ∀ n, |(P n:ℝ)| ≤ B)
    (ap : 0 < a) (large : a^2 ≤ T) :
    ‖normalize s a r - normalize u a (-r)‖ ≤
      r * (charge P a T + (B/a)/((T:ℝ)+1)) := by
  have l := (SignedAbel.limit rule cap p off zero).const_mul (normalize s a r)
  have m := (SignedAbel.limit rule cap q off' other).const_mul (normalize u a (-r))
  rw [mul_one] at l m
  apply le_of_tendsto (l.sub m).norm
  filter_upwards [eventually_ge_atTop T] with n le
  exact (finite p q common gap lo hi ap P n).trans
    (mul_le_mul_of_nonneg_left (charge_bound ap cap large le) lo)

theorem exclude {s u : ℂ} {r B : ℝ} {T : ℕ}
    (p : 0 < s.re) (q : 0 < u.re) (common : s.re + u.re = 1)
    (same : s.im = u.im) (gap : s-u = (r:ℂ)) (lo : 0 < r) (hi : r ≤ 1)
    (off : s ≠ 1) (off' : u ≠ 1) (zero : riemannZeta s = 0) (other : riemannZeta u = 0)
    {row : ResidueRow} {P : ℕ → ℚ} (rule : Prefix row P) (cap : ∀ n, |(P n:ℝ)| ≤ B)
    (large : (4:ℝ)^2 ≤ T) (height : 10 ≤ |s.im|)
    (cheap : ‖s*(s+1)‖ * (charge P 4 T + (B/4)/((T:ℝ)+1)) < 5/2) : False := by
  have pair : ((s+u)/2).re = 1/2 := by rw [Complex.div_ofNat_re,Complex.add_re,common]
  have under := four p q common same gap lo.le height
  have ceiling := necessary p q pair gap lo.le hi off off' zero other rule cap
    (by norm_num : (0:ℝ)<4) large
  have both := under.trans (mul_le_mul_of_nonneg_left ceiling (norm_nonneg _))
  linarith only [both, mul_lt_mul_of_pos_right cheap lo]

end CleanPeaches.Horizontal

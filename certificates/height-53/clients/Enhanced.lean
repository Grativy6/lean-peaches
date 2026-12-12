import clients.SecondRowKernel
import clients.PairedAbel

/-! A signed direction can be added with the observed separation and
subtracted at the conjugate point. The two observations still measure one. -/
noncomputable section
namespace CleanPeaches.SecondRow
open Horizontal PowerDifference SignedAbel Finset Filter
open scoped Topology

def enhanced (s : ℂ) (P Q : ℕ → ℚ) (r : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (((P (i+1):ℝ)+r*(Q (i+1):ℝ):ℝ):ℂ) * second s ((i:ℝ)+1)

def total (P Q : ℕ → ℚ) (a : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, priceAt a (P (i+1)) (Q (i+1)) ((i:ℝ)+1)

structure Pair where
  P : ℕ → ℚ
  Q : ℕ → ℚ
  B : ℝ
  C : ℝ
  first : ResidueRow
  adjusted : ResidueRow
  firstRule : Prefix first P
  secondRule : Prefix adjusted (fun n ↦ P n + Q n)
  baseLimit : ∀ k, |(P k:ℝ)| ≤ B
  correctionLimit : ∀ k, |(Q k:ℝ)| ≤ C

theorem Pair.bound (z : Pair) (n : ℕ) : |((z.P n + z.Q n:ℚ):ℝ)| ≤ z.B+z.C := by
  rw [Rat.cast_add]
  exact (abs_add_le ..).trans (add_le_add (z.baseLimit _) (z.correctionLimit _))

theorem Pair.measured (z : Pair) (r : ℝ) {s : ℂ}
    (sp : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0) :
    Tendsto (enhanced s z.P z.Q r) atTop (𝓝 1) := by
  have l := SignedAbel.limit z.firstRule z.baseLimit sp off zero
  have m := SignedAbel.limit z.secondRule z.bound sp off zero
  have full := l.add ((m.sub l).const_mul (r:ℂ))
  rw [sub_self,mul_zero,add_zero] at full
  apply full.congr
  intro n
  simp only [weightedSum,enhanced,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem outer_cell {a k p q B C : ℝ} (ap : 0 < a) (large : a^2 ≤ k)
    (b : |p| ≤ B) (c : |q| ≤ C) :
    priceAt a p q k ≤ ((B+2*C)/a) / (k*(k+1)) := by
  have kp := (pow_pos ap 2).trans_le large
  have sq := (Real.le_sqrt ap.le kp.le).mpr large
  have h := mul_le_mul_of_nonneg_left sq ap.le
  have base := abs_add_le ((a^2-(k+1))*p) ((a^2+(k+1))*q)
  rw [abs_mul,abs_mul,abs_of_nonpos (by linarith : a^2-(k+1) ≤ 0),
    abs_of_nonneg (by positivity : 0 ≤ a^2+(k+1))] at base
  have first : feeTop a p q k ≤ (B+2*C)*(k+2) := by
    unfold feeTop
    linarith only [base,abs_sub p q,
      mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ k+2),
      mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ k+2),
      mul_le_mul_of_nonneg_right h (abs_nonneg q),mul_nonneg (sq_nonneg a) (abs_nonneg p)]
  unfold priceAt
  exact (div_le_div_of_nonneg_right first (by positivity :
    0 ≤ a*k*(k+1)*(k+2))).trans_eq (by field_simp)

def fullPrice (z : Pair) (a : ℝ) (T : ℕ) :=
  total z.P z.Q a T + ((z.B+2*z.C)/a)/((T:ℝ)+1)

theorem Pair.tail (z : Pair) {T n : ℕ} {a : ℝ} (ap : 0 < a) (stop : a^2 ≤ T)
    (le : T ≤ n) : total z.P z.Q a n ≤ fullPrice z a T := by
  let f := (z.B+2*z.C)/a
  have b := (abs_nonneg _).trans (z.baseLimit 0)
  have c := (abs_nonneg _).trans (z.correctionLimit 0)
  have nn : 0 ≤ f := by dsimp [f];positivity
  have growth : total z.P z.Q a n + f/((n:ℝ)+1) ≤ fullPrice z a T := by
    induction n,le using Nat.le_induction with
    | base => exact le_rfl
    | succ n late ih =>
      have small : a^2 ≤ (n:ℝ)+1 :=
        stop.trans ((Nat.cast_le.mpr late).trans (le_add_of_nonneg_right zero_le_one))
      have bound : priceAt a (z.P (n+1)) (z.Q (n+1)) (n+1) ≤
          f/((n:ℝ)+1) - f/(((n+1:ℕ):ℝ)+1) := by
        refine (outer_cell ap small (z.baseLimit _) (z.correctionLimit _)).trans_eq ?_
        rw [Nat.cast_add_one]
        unfold f
        field_simp
        ring
      unfold total at ih ⊢
      rw [sum_range_succ]
      linarith only [ih,bound]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ f/((n:ℝ)+1))).trans growth

theorem Pair.difference (z : Pair) {s u : ℂ} {a r : ℝ} {T : ℕ}
    (sp : 0 < s.re) (up : 0 < u.re) (common : ((s+u)/2).re = 1/2)
    (gap : s-u = (r:ℂ)) (lo : 0 ≤ r) (hi : r ≤ 1)
    (off : s ≠ 1) (off' : u ≠ 1) (zero : riemannZeta s = 0) (other : riemannZeta u = 0)
    (ap : 0 < a) (stop : a^2 ≤ T) :
    ‖normalize s a r - normalize u a (-r)‖ ≤ r * fullPrice z a T := by
  have l := (z.measured r sp off zero).const_mul (normalize s a r)
  have m := (z.measured (-r) up off' other).const_mul (normalize u a (-r))
  rw [mul_one] at l m
  apply le_of_tendsto (l.sub m).norm
  filter_upwards [eventually_ge_atTop T] with n le
  apply le_trans _ (mul_le_mul_of_nonneg_left (z.tail ap stop le) lo)
  unfold enhanced total
  rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  rw [neg_mul,← sub_eq_add_neg]
  exact cell sp up common gap lo hi ap (by positivity) _ _

end CleanPeaches.SecondRow

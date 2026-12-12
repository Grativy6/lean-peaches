import clients.HeightClient

/-! The same-height test with a variable center. Its price is a finite
sum and a rational endpoint fee when a and B are rational. -/
noncomputable section
namespace CleanPeaches.MovingScale
open Complex Horizontal SignedAbel PowerDifference Filter
open scoped ComplexConjugate

def price (P : ℕ → ℚ) (a B : ℝ) (n : ℕ) :=
  charge P a n + (B/a)/((n:ℝ)+1)

structure Trial where
  row : ResidueRow
  P : ℕ → ℚ
  a : ℝ
  B : ℝ
  n : ℕ
  large : 1 ≤ a
  paid : a^2 ≤ n
  rule : Prefix row P
  cap : ∀ k : ℕ, |(P k:ℝ)| ≤ B

/-- Reflection and conjugation produce the matching observation at the same height. -/
theorem companion {s : ℂ} (high : 1/2 < s.re) (zero : riemannZeta s = 0) :
    ∃ (u : ℂ) (r : ℝ), 0 < s.re ∧ 0 < u.re ∧ s.re+u.re = 1 ∧ s.im = u.im ∧
    ((s+u)/2).re = 1/2 ∧ s-u = (r:ℂ) ∧ 0 < r ∧ r ≤ 1 ∧ 10 ≤ |s.im| ∧
    s ≠ 1 ∧ u ≠ 1 ∧ riemannZeta u = 0 := by
  have small : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h zero
  have off : s ≠ 1 := by rintro rfl; simp at small
  have height : 10 ≤ |s.im| := le_of_not_gt fun h ↦ HeightTen.right_half high.le off h.le zero
  let u := conj (1-s)
  let r := 2*s.re-1
  have rp : 0 < r := by dsimp [r];linarith
  have limit : r ≤ 1 := by dsimp [r];linarith
  have re : u.re = 1-s.re := by simp [u]
  have im : u.im = s.im := by simp [u]
  have sp : 0 < s.re := by linarith
  have up : 0 < u.re := by linarith
  have uoff : u ≠ 1 := by intro h;rw [h,one_re] at re;linarith
  have hz : completedRiemannZeta s = 0 := by
    have gamma : s.Gammaℝ ≠ 0 := by
      intro g
      obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp g
      rw [hn,neg_re,two_mul,add_re,natCast_re] at high
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [riemannZeta_def_of_ne_zero (ne_zero_of_re_pos sp),div_eq_zero_iff] at zero
    exact zero.resolve_right gamma
  have other : riemannZeta u = 0 := by
    rw [show u = conj (1-s) from rfl,riemannZeta_conj,
      riemannZeta_def_of_ne_zero (sub_ne_zero.mpr off.symm),
      completedRiemannZeta_one_sub,hz,zero_div,map_zero]
  have gap : s-u = (r:ℂ) := by
    apply Complex.ext
    · rw [sub_re,ofReal_re,re]; unfold r;ring
    · rw [sub_im,ofReal_im,im,sub_self]
  have sum : s.re + u.re = 1 := by linarith
  have common : ((s+u)/2).re = 1/2 := by rw [div_ofNat_re, add_re,sum]
  exact ⟨u,r,sp,up,sum,im.symm,common,gap,rp,limit,height,off,uoff,other⟩

namespace Trial

def cost (t : Trial) := price t.P t.a t.B t.n

theorem positive (t : Trial) : 0 < t.a := zero_lt_one.trans_le t.large

theorem bound_nonneg (t : Trial) : 0 ≤ t.B := (abs_nonneg _).trans (t.cap 0)

theorem cost_nonneg (t : Trial) : 0 ≤ t.cost := by
  have p := t.positive
  have b := t.bound_nonneg
  unfold cost price charge
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by unfold rate; positivity) (by positivity)

/-- Every candidate on the right would require a minimum price.
The separation has been cancelled only after proving it positive. -/
theorem demand (t : Trial) {s : ℂ} (high : 1/2 < s.re) (zero : riemannZeta s = 0) :
    2*Real.log t.a - 1/4 ≤ ‖s*(s+1)‖ * t.cost := by
  obtain ⟨u,r,sp,up,sum,im,common,gap,rp,limit,height,off,uoff,other⟩ := companion high zero
  have below := separated sp up sum im gap rp.le height t.large
  have above := necessary sp up common gap rp.le limit off uoff zero other t.rule t.cap
    t.positive t.paid
  apply le_of_mul_le_mul_right _ rp
  exact (below.trans (mul_le_mul_of_nonneg_left above (norm_nonneg _))).trans_eq
    (by rw [mul_left_comm,mul_comm r]; unfold cost price;ring)

theorem right (t : Trial) {s : ℂ} (high : 1/2 < s.re)
    (cert : ‖s*(s+1)‖ * t.cost < 2*Real.log t.a - 1/4) : riemannZeta s ≠ 0 :=
  fun zero ↦ (t.demand high zero).not_gt cert

end Trial

/-- A family with arbitrarily high leverage gives the exact stock target. -/
theorem rh_of_trials (family : ∀ L : ℝ, 0 < L → ∃ t : Trial,
    L * t.cost < 2*Real.log t.a - 1/4) : _root_.RiemannHypothesis := by
  apply rh_of_right
  intro s high _
  have sp : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have plus : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re,one_re];linarith)
  obtain ⟨t,cert⟩ := family _ (norm_pos_iff.mpr (mul_ne_zero sp plus))
  exact t.right high cert

theorem rh_of_bounded_cost {C : ℝ}
    (cheap : ∀ K : ℝ, ∃ t : Trial, K ≤ t.a ∧ t.cost ≤ C) :
    _root_.RiemannHypothesis := by
  apply rh_of_trials
  intro L p
  obtain ⟨t,late,budget⟩ := cheap (Real.exp ((L*C+1)/2))
  have logbound := (Real.le_log_iff_exp_le t.positive).mpr late
  exact ⟨t,by linarith only [logbound,mul_le_mul_of_nonneg_left budget p.le]⟩

/-- For any actual zero on or to the right of the line, a bounded
center also bounds how small the comparison price can be. -/
theorem fee_le {a x : ℝ} (ap : 0 < a) (xp : 1 ≤ x) :
    fee x ≤ a*(a^2+1) * rate a x := by
  have pos := zero_lt_one.trans_le xp
  have d := neg_le_abs (a^2-(x+1))
  have nn := mul_nonneg (sq_nonneg a) (abs_nonneg (a^2-(x+1)))
  have lo : x+2 ≤ (a^2+1) * (|a^2-(x+1)|+1) := by linarith only [d,nn]
  have root := Real.one_le_sqrt.mpr xp
  unfold fee rate
  field_simp
  nlinarith only [lo,mul_le_mul_of_nonneg_left root (by positivity :
    0 ≤ (a^2+1)*(|a^2-(x+1)|+1))]

theorem Trial.floor (t : Trial) {s : ℂ} (p : 1/2 ≤ s.re) (off : s ≠ 1)
    (zero : riemannZeta s = 0) :
    1 ≤ ‖s‖*‖s+1‖ * (t.a*(t.a^2+1)*t.cost) := by
  have sq : (1:ℝ)^2 ≤ (t.n:ℝ) :=
    (pow_le_pow_left₀ zero_le_one t.large 2).trans t.paid
  have need := SignedAbel.obstruction t.rule t.cap zero_lt_one sq p off zero
  have finite : bill t.P t.n ≤ t.a*(t.a^2+1)*charge t.P t.a t.n := by
    unfold bill charge
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (t.a*(t.a^2+1))]
    exact mul_le_mul_of_nonneg_left (fee_le t.positive (by simp)) (abs_nonneg _)
  have rest : (t.B/1)/((t.n:ℝ)+1) ≤
      t.a*(t.a^2+1)*((t.B/t.a)/((t.n:ℝ)+1)) := by
    have ap := t.positive
    field_simp
    nlinarith only [mul_nonneg t.bound_nonneg (sq_nonneg t.a)]
  unfold Trial.cost price
  rw [mul_add (t.a*(t.a^2+1))]
  exact need.trans (mul_le_mul_of_nonneg_left (add_le_add finite rest) (by positivity))

/-- If the row fits the first H addresses, its cumulative error vanishes
through H as well. -/
theorem zero_prefix {row : ResidueRow} {P : ℕ → ℚ} {H : ℕ} (rule : Prefix row P)
    (fit : row.FitsThrough H) (k : ℕ) (le : k ≤ H) : P k = 0 := by
  induction k with
  | zero => exact rule.1
  | succ n ih =>
    have h := rule.2 n
    rw [fit _ (by omega) le,ih (by omega),sub_zero,sub_self] at h
    exact h

theorem prefix_price {row : ResidueRow} {P : ℕ → ℚ} {a : ℝ} {H N : ℕ}
    (rule : Prefix row P) (fit : row.FitsThrough H) (ap : 0 < a) (large : a^2 ≤ H)
    (le : H ≤ N) {B : ℝ} (nn : 0 ≤ B)
    (cap : ∀ k ≤ N, |(P k:ℝ)| ≤ B) :
    charge P a N ≤ (B/a)/((H:ℝ)+1) := by
  let Q (n : ℕ) := if n ≤ N then P n else 0
  have ok (k : ℕ) : |(Q k:ℝ)| ≤ B := by
    by_cases h : k ≤ N
    · simpa only [Q,ite_eq_left h] using cap k h
    · simpa only [Q,ite_eq_right h,Rat.cast_zero,abs_zero] using nn
  have vanish : charge Q a H = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have small : i+1 ≤ H := Finset.mem_range.mp hi
    simp only [Q,ite_eq_left (small.trans le),zero_prefix rule fit _ small,Rat.cast_zero,
      abs_zero,zero_mul]
  have h := charge_bound ap ok large le
  rw [vanish,zero_add] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Q,ite_eq_left (show i+1 ≤ N from Finset.mem_range.mp hi)]

/-- At increasing integer scales, three powers cover successively the
exact prefix, the finite test and a coarse global remainder. -/
def CubicWindow (C : ℝ) : Prop :=
  ∀ K : ℕ, ∃ a ≥ K, ∃ (row : ResidueRow) (P : ℕ → ℚ),
    Prefix row P ∧ row.FitsThrough (a^2) ∧
    (∀ k ≤ a^3, |(P k:ℝ)| ≤ C*(a:ℝ)^3) ∧
    (∀ k, |(P k:ℝ)| ≤ C*(a:ℝ)^4)

theorem rh_of_cubic {C : ℝ} (nn : 0 ≤ C) (family : CubicWindow C) : _root_.RiemannHypothesis := by
  apply rh_of_bounded_cost (C:=2*C)
  intro K
  obtain ⟨L,large⟩ := exists_nat_gt K
  obtain ⟨a,late,row,P,rule,fit,first,last⟩ := family (max L 1)
  have pos : 0 < a := by omega
  have ap : (0:ℝ) < a := by positivity
  have one : (1:ℝ) ≤ a := by exact_mod_cast pos
  have pos2 : (a:ℝ)^2 ≤ ((a^2:ℕ):ℝ) := by simp
  have step : a^2 ≤ a^3 := Nat.pow_le_pow_right pos (by decide)
  let t : Trial := ⟨row,P,a,C*(a:ℝ)^4,a^3,one,
    pos2.trans (Nat.cast_le.mpr step),rule,last⟩
  refine ⟨t,large.le.trans (Nat.cast_le.mpr ((le_max_left ..).trans late)),?_⟩
  have early := prefix_price rule fit ap pos2 step (by positivity : 0 ≤ C*(a:ℝ)^3) first
  have price1 : charge P a (a^3) ≤ C := by
    apply early.trans
    rw [Nat.cast_pow]
    field_simp
    nlinarith
  have price2 : (C*(a:ℝ)^4 / a) / (((a^3:ℕ):ℝ)+1) ≤ C := by
    rw [Nat.cast_pow]
    field_simp
    nlinarith
  change charge P a (a^3) + (C*(a:ℝ)^4 / a) / (((a^3:ℕ):ℝ)+1) ≤ 2*C
  linarith only [price1,price2]

end CleanPeaches.MovingScale

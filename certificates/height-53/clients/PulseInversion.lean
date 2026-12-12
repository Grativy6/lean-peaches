import clients.Pulse
import clients.OddQuotients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The parity column on reciprocal cells has a particularly simple
Möbius inversion. This converts one measurement of the step at 1/2
into a finite signed sum of the small-cutoff primitives. -/
noncomputable section
namespace CleanPeaches.Pulse
open Complex MeasureTheory Filter OddQuotients

theorem inversion {N k : ℕ} (positive : 0 < k) (short : k ≤ N) :
    (∑ d ∈ Finset.Ioc 0 N, mu d * oddBit d k) = if k = 1 then 1 else -1 := by
  have support : Finset.Ioc 0 k ⊆ Finset.Ioc 0 N := fun d hd ↦
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1,(Finset.mem_Ioc.mp hd).2.trans short⟩
  have trim : tail 0 k = (∑ d ∈ Finset.Ioc 0 N, mu d * oddBit d k) := by
    apply Finset.sum_subset support
    intro d hd miss
    have high : k < d := lt_of_not_ge fun le ↦ miss
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1,le⟩)
    simp [oddBit,Nat.div_eq_of_lt high]
  rw [← trim]
  by_cases one : k = 1
  · subst k
    decide +kernel
  rw [ite_eq_right one]
  have h := parity_formula 0 k
  have cap (j : ℕ) : (MovingPair.base 0).value j = 0 := by
    simp [MovingPair.floor_reading, FirstPower.moebiusSlope]
  have zero : anchor 0 = 0 := by simp [anchor,FirstPower.moebiusSlope]
  simp only [ScaleDifference.change,ScaleDifference.parent,ScaleDifference.error,
    ite_eq_right positive.ne',ite_eq_right (show k/2 ≠ 0 by omega),cap,zero,zero_mul,add_zero] at h
  linarith only [h]

def atom (d : ℕ) := (ArithmeticFunction.moebius d : ℂ)

theorem pulse_sum {N : ℕ} (large : 2 ≤ N) {x : ℝ} (low : 1/(N:ℝ) < x) (high : x ≤ 1) :
    (∑ d ∈ Finset.Ioc 0 N, atom d * bit ((d:ℝ)*x)) = if 1/2 < x then 1 else -1 := by
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have xp : 0 < x := lt_trans (by positivity) low
  have pos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr ((one_le_inv₀ xp).mpr high)
  have within : ⌊x⁻¹⌋₊ < N := by
    rw [Nat.floor_lt (by positivity),inv_lt_comm₀ xp np,← one_div]
    exact low
  have one : ⌊x⁻¹⌋₊ = 1 ↔ 1/2 < x := by
    rw [show ⌊x⁻¹⌋₊ = 1 ↔ ⌊x⁻¹⌋₊ < 2 by omega, Nat.floor_lt (by positivity),
      Nat.cast_ofNat,inv_lt_comm₀ xp (by norm_num : (0:ℝ)<2),one_div]
  have h := congrArg (fun q : ℚ ↦ (q:ℂ)) (inversion pos within.le)
  have form (d : ℕ) : bit ((d:ℝ)*x) = (oddBit d ⌊x⁻¹⌋₊ : ℂ) := by
    rw [bit_value,mul_inv_rev,← div_eq_mul_inv,Nat.floor_div_natCast]
    simp [oddBit]
  simp only [form,atom]
  simpa only [Rat.cast_sum,Rat.cast_mul,mu,Rat.cast_intCast,apply_ite,Rat.cast_one,
    Rat.cast_neg,one] using h

def mix (s : ℂ) (N : ℕ) (x : ℝ) :=
  ∑ d ∈ Finset.Ioc 0 N, atom d * kernel s d x

theorem mix_eq (s : ℂ) {N : ℕ} (large : 2 ≤ N) {x : ℝ} (low : 1/(N:ℝ) < x) (high : x ≤ 1) :
    mix s N x = wave s x * (if 1/2 < x then 1 else -1) := by
  rw [← pulse_sum large low high,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold kernel
  ring

theorem mix_integrable {s : ℂ} (p : 0 < s.re) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    IntervalIntegrable (mix s N) volume a b := by
  rw [show mix s N = ∑ d ∈ Finset.Ioc 0 N, (fun x ↦ atom d * kernel s d x) by
    funext x; simp [mix]]
  exact IntervalIntegrable.sum (s:=Finset.Ioc 0 N)
    (fun (d : ℕ) _ ↦ (integrable p d ha ab).const_mul (atom d))

def mainTerm (s : ℂ) : ℂ := 1 - 2*((1/2:ℝ):ℂ)^s

theorem evaluate {s : ℂ} (p : 0 < s.re) {N : ℕ} (large : 2 ≤ N) :
    s * (∫ x in 1/(N:ℝ)..1, mix s N x) =
      mainTerm s + ((1/(N:ℝ):ℝ):ℂ)^s := by
  have n : (2:ℝ) ≤ N := by exact_mod_cast large
  have h : 1/(N:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) n
  have np : 0 < (N:ℝ) := by linarith
  have lo : (∫ x in 1/(N:ℝ)..(1/2:ℝ), mix s N x) =
      -∫ x in 1/(N:ℝ)..(1/2:ℝ), wave s x := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le h] at hx
    rw [mix_eq s large hx.1 (by linarith [hx.2]),ite_eq_right (not_lt.mpr hx.2),mul_neg_one]
  have hi : (∫ x in (1/2:ℝ)..1, mix s N x) = ∫ x in (1/2:ℝ)..1, wave s x := by
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    rw [mix_eq s large (h.trans_lt hx.1) hx.2,ite_eq_left hx.1,mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mix_integrable p N (by positivity) h) (mix_integrable p N (by norm_num) (by norm_num)),
    lo,hi,wave_integral p,wave_integral p,ofReal_one,one_cpow,mainTerm]
  have nz := ne_zero_of_re_pos p
  field_simp
  ring

/-- Apart from the line Re(s) = 1, the main term has nonzero magnitude. -/
theorem main_ne {s : ℂ} (small : s.re < 1) : mainTerm s ≠ 0 := by
  intro e
  have eq := congrArg norm (sub_eq_zero.mp e)
  rw [norm_one,norm_mul,Complex.norm_ofNat,norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<1/2)] at eq
  have lt := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ)<1/2) (by norm_num) small
  rw [Real.rpow_one] at lt
  linarith only [lt,eq]

theorem boundary {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {N : ℕ} (np : 0 < N) :
    part s ((N+1:ℕ):ℝ) (1/(N:ℝ)) = 0 := by
  have pos : (0:ℝ) < N := by positivity
  let a := ((N+1:ℕ):ℝ)
  have ap : 0 < a := by dsimp [a]; positivity
  have big : 1 ≤ a*(1/(N:ℝ)) := by
    dsimp [a]
    rw [mul_one_div, le_div_iff₀ pos,Nat.cast_add_one]
    linarith
  have e := scale (u:=1) s (zero_lt_one.trans_le big)
  rw [total_zero p off zero big,mul_zero,mul_one] at e
  have h := scale (u:=1/(N:ℝ)) s ap
  rw [← e] at h
  exact (mul_eq_zero.mp h).resolve_left
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ap.ne')))

open Finset MertensEnvelope

theorem summation (N : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ Ioc 0 N, atom d * f d) =
      (∑ d ∈ Ioc 0 N, (mertens d:ℂ) * (f d - f (d+1))) + (mertens N:ℂ)*f (N+1) := by
  induction N with
  | zero => simp [mertens]
  | succ n ih =>
    have eq : (mertens (n+1):ℂ) = (mertens n:ℂ) + atom (n+1) := by
      rw [mertens,sum_Ioc_succ_top (Nat.zero_le _)]
      simp [mertens,atom]
    rw [sum_Ioc_succ_top (Nat.zero_le n),sum_Ioc_succ_top (Nat.zero_le n),ih,eq]
    ring

theorem finite_zero {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    mainTerm s + ((1/(N:ℝ):ℝ):ℂ)^s =
      -(s * ∑ d ∈ Ioc 0 N, (mertens d:ℂ) *
        (part s d (1/(N:ℝ)) - part s (↑(d+1:ℕ)) (1/(N:ℝ)))) := by
  have np : 0 < N := by omega
  let u : ℝ := 1/(N:ℝ)
  have up : 0 < u := by dsimp [u]; positivity
  have le : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one (by positivity)]
    exact Nat.one_le_cast.mpr np
  have f (d : ℕ) (hd : d ∈ Ioc 0 N) :
      (∫ x in u..1, atom d * kernel s d x) = -(atom d * part s d u) := by
    have full := total_zero p off zero (Nat.one_le_cast.mpr (mem_Ioc.mp hd).1)
    have adj := intervalIntegral.integral_add_adjacent_intervals (integrable p d le_rfl up.le)
      (integrable p d up.le le)
    change part s d u + _ = part s d 1 at adj
    rw [full] at adj
    rw [intervalIntegral.integral_const_mul]
    linear_combination atom d * adj
  have obs : (∫ x in u..1, mix s N x) =
      -(∑ d ∈ Ioc 0 N, atom d * part s d u) := by
    unfold mix
    rw [intervalIntegral.integral_finsetSum (f:=fun (d : ℕ) x ↦ atom d * kernel s d x)
      (fun d _ ↦ (integrable p d up.le le).const_mul _),
      sum_congr rfl f,sum_neg_distrib]
  rw [summation N (fun d ↦ part s d u),boundary p off zero np,mul_zero,add_zero] at obs
  rw [← evaluate p large]
  change s * (∫ x in u..1, mix s N x) = _
  rw [obs,mul_neg]

/-- A nontrivial zero forces this lower bound at every cutoff, with one
fixed main term and one fixed constant depending only on the zero. -/
theorem obstruction {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (zero : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    ‖mainTerm s‖ * (N:ℝ)^s.re ≤
      1 + ‖s‖ * (1 + ‖s‖/s.re) * ∑ d ∈ Ioc 0 N, |(mertens d:ℝ)| / d := by
  have off : s ≠ 1 := by rintro rfl; simp at small
  have pos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let u := 1/(N:ℝ)
  have up : 0 < u := by dsimp [u]; positivity
  let f (d : ℕ) := (mertens d:ℂ) * (part s d u - part s (↑(d+1:ℕ)) u)
  have bound : ‖∑ d ∈ Ioc 0 N, f d‖ ≤
      (1 + ‖s‖/s.re) * u^s.re * ∑ d ∈ Ioc 0 N, |(mertens d:ℝ)| / d := by
    apply (norm_sum_le ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have dp : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    unfold f
    rw [norm_mul,norm_ratCast,Nat.cast_add_one]
    exact (mul_le_mul_of_nonneg_left (difference p small.le dp up) (abs_nonneg _)).trans_eq (by ring)
  have total : mainTerm s = -(s * ∑ d ∈ Ioc 0 N, f d) - (u:ℂ)^s :=
    eq_sub_of_add_eq (finite_zero p off zero large)
  have cost := norm_sub_le (-(s * ∑ d ∈ Ioc 0 N, f d)) ((u:ℂ)^s)
  rw [← total, norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos up] at cost
  have fee := cost.trans (add_le_add_left (mul_le_mul_of_nonneg_left bound (norm_nonneg s)) _)
  have inv : u^s.re = ((N:ℝ)^s.re)⁻¹ := by rw [show u = (N:ℝ)⁻¹ by simp [u],Real.inv_rpow pos.le]
  rw [inv] at fee
  apply (le_div_iff₀ (Real.rpow_pos_of_pos pos _)).mp
  exact fee.trans_eq (by ring)

end CleanPeaches.Pulse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace RingLab.NineDesign
open Real

/-! The analytic inequality used in the interval check near the Porch
layout. u is the angular displacement of the added triple away from
the center. t is the displacement of the test direction. Both are in
radians. 'level' is the signed target error in units of the gauge error. -/

def K := (7+4*√3)/3

def band (u t : ℝ) :=
  2+2*√3*cos t+4*cos (t-u)+2*sin t*sin (3*u)

def noise (u t : ℝ) :=
  (1+2*√3*cos t-2*sin t*sin (3*t)+cos (3*t)/cos (3*u)*band u t)/3

def level (r u t : ℝ) := noise u t + 4*r*cos (3*t)*cos (3*(t-u)/2)

def a := 25+9*√3
def b := 35+11*√3

def quadratic (r u t : ℝ) :=
  2*(a*u^2+10*u*t-b*t^2)-27*r*(5*t^2-2*u*t+u^2)

private theorem lower_sine {x : ℝ} (lo : 0≤x) (hi : x≤1) :
    x-x^3/4 ≤ sin x := by
  have e := (abs_le.mp (sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg lo]))).1
  rw [abs_of_nonneg lo] at e
  have := mul_le_mul_of_nonneg_left (show x^2≤1 by nlinarith) (pow_nonneg lo 3)
  nlinarith [pow_nonneg lo 3]

private theorem cos_control {u : ℝ} (small : u^2≤1/100) :
    0<cos (3*u) ∧ cos (3*u) ≤ 1-9/2*u^2+5*u^4 ∧ cos (3*u) ≤ 1-4*u^2 := by
  have pos : 0<cos (3*u) := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=3*u)]
  have h := (abs_le.mp (cos_bound (by
    rw [abs_le]
    constructor <;> nlinarith : |3*u| ≤ 1))).2
  rw [show |3*u|^4 = (3*u)^4 by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]] at h
  have high : cos (3*u) ≤ 1-9/2*u^2+5*u^4 := by nlinarith [sq_nonneg (u^2)]
  exact ⟨pos,high,by nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg u)]⟩

private theorem ratio {u t : ℝ} (small : u^2≤1/100) (le : 25*t^2≤u^2) :
    9/2*(u^2-t^2)+10*u^4 ≤ cos (3*t)/cos (3*u)-1 := by
  obtain ⟨pos,hi,upper⟩ := cos_control small
  rw [le_sub_iff_add_le,le_div_iff₀ pos]
  let m := 9/2*(u^2-t^2)
  have low : 4*u^2≤m := by unfold m;nlinarith
  have mpos : 0≤m := le_trans (by positivity) low
  have e := mul_le_mul_of_nonneg_left upper (show 0≤m+10*u^4 by positivity)
  have d : m-5*u^4 ≤ cos (3*t)-cos (3*u) := by
    unfold m
    linarith [one_sub_sq_div_two_le_cos (x:=3*t)]
  change (m+10*u^4+1)*cos (3*u) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg u),sq_nonneg (u^2),sq_nonneg (u^3)]

private theorem sine_product {u t : ℝ} (pos : 0≤t) (lim : 5*t≤u)
    (small : u^2≤1/100) : 6*t*u-4*u^4 ≤ 2*sin t*sin (3*u) := by
  have h : 0≤u := by linarith
  have e : 3*u≤1 := by nlinarith
  have k := lower_sine pos (by linarith)
  have l := lower_sine (by linarith : 0≤3*u) e
  have tp : 0 ≤ t-t^3/4 := by
    nlinarith [mul_le_mul_of_nonneg_left (show t^2≤1 by nlinarith) pos]
  have up : 0 ≤ 3*u-(3*u)^3/4 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (3*u)^2≤1 by nlinarith) h]
  have mul := mul_le_mul k l up (tp.trans k)
  have bound := mul_le_mul
    (show t*u≤u^2/5 by nlinarith [mul_le_mul_of_nonneg_right lim h])
    (show t^2+9*u^2≤10*u^2 by nlinarith)
    (by positivity) (by positivity)
  nlinarith [show 0≤t^3*u^3 by positivity,sq_nonneg (u^2)]

private theorem noise_bound {u t : ℝ} (positive : 0<u) (pos : 0≤t) (lim : 5*t≤u)
    (small : u^2≤1/100) :
    a*u^2+10*u*t-b*t^2 < 3*(noise u t-K) := by
  let D := 6+2*√3
  let m := 9/2*(u^2-t^2)
  let h := -√3*t^2-2*(t-u)^2+6*t*u
  have ht : 25*t^2≤u^2 := by nlinarith
  have hw : 0≤√3 := Real.sqrt_nonneg _
  have hu : √3≤2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have e : D+h-4*u^4 ≤ band u t := by
    unfold D h band
    linarith [sine_product pos lim small,
      mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=t)) hw,
      one_sub_sq_div_two_le_cos (x:=t-u)]
  have low : D-3*u^2 ≤ band u t := by
    apply le_trans _ e
    unfold h
    nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg u),
      mul_le_mul_of_nonneg_right hu (sq_nonneg t),mul_nonneg pos positive.le]
  have big : 5≤D-3*u^2 := by unfold D;linarith
  have mp : 0≤m := by unfold m;nlinarith
  have mu : m≤9/2*u^2 := by unfold m;nlinarith
  have key : D+h+D*m < cos (3*t)/cos (3*u)*band u t := by
    have r : m+10*u^4 ≤ cos (3*t)/cos (3*u)-1 := ratio small ht
    have prod := mul_le_mul r low (by linarith) (le_trans (show 0≤m+10*u^4 by positivity) r)
    have gain := mul_le_mul_of_nonneg_left big (show 0≤10*u^4 by positivity)
    linarith [mul_le_mul_of_nonneg_left mu (sq_nonneg u),show 0<u^4 by positivity]
  have st : sin t*sin (3*t) ≤ 3*t^2 := by
    have a := Real.abs_sin_le_abs (x:=t)
    have b := Real.abs_sin_le_abs (x:=3*t)
    rw [abs_of_nonneg pos] at a
    rw [abs_of_nonneg (show 0≤3*t by linarith)] at b
    have r := mul_le_mul a b (abs_nonneg _) pos
    rw [←abs_mul] at r
    linarith [le_abs_self (sin t*sin (3*t))]
  unfold D h m at key
  unfold a b noise K
  linarith [mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=t)) hw]

/-- The strict fourth-order remainder is important at the crossover. -/
theorem excess {r u t : ℝ} (hr : 0≤r) (hu : 0<u) (ht : 0≤t) (lim : 5*t≤u)
    (small : u^2≤1/100) :
    quadratic r u t < 6*(level r u t-(K+4*r)) := by
  have x : 1-(3*t)^2/2-(3*(t-u)/2)^2/2 ≤ cos (3*t)*cos (3*(t-u)/2) := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=3*t),
      one_sub_sq_div_two_le_cos (x:=3*(t-u)/2),
      mul_nonneg (sub_nonneg.mpr (cos_le_one (3*t))) (sub_nonneg.mpr (cos_le_one (3*(t-u)/2)))]
  unfold quadratic level
  linarith [noise_bound hu ht lim small,mul_le_mul_of_nonneg_left x hr]

def critical (k : ℝ) := 2*(a+10*k-b*k^2)/(27*(1-2*k+5*k^2))

def root (k : ℝ) := (b-25)*k^2-(b+5*a)*k+(5+a)=0

/-- A factorization identifies the direction where the quadratic term
vanishes and gives the strict loss in every direction above the threshold. -/
theorem factor {k : ℝ} (hk : root k) (u t : ℝ) :
    quadratic (critical k) u t= -(2*b+135*critical k)*(t-k*u)^2 := by
  have den : 0<27*(1-2*k+5*k^2) := by nlinarith [sq_nonneg (5*k-1)]
  have eq : critical k*(27*(1-2*k+5*k^2))=2*(a+10*k-b*k^2) :=
    div_mul_cancel₀ _ den.ne'
  have e : (20+54*critical k)-2*k*(2*b+135*critical k)=0 := by
    apply mul_left_cancel₀ den.ne'
    unfold root at hk
    linear_combination 108*hk + (54-270*k)*eq
  unfold quadratic
  linear_combination (u*t-k*u^2)*e - u^2*eq

theorem center_wins {k r u : ℝ} (hk : root k) (k0 : 0≤k) (k1 : k≤1/5)
    (hr : 0≤r) (le : r≤critical k) (hu : 0<u) (small : u^2≤1/100) :
    K+4*r < level r u (k*u) := by
  have cap := excess hr hu (mul_nonneg k0 hu.le)
    (show 5*(k*u)≤u by linarith [mul_le_mul_of_nonneg_right k1 hu.le]) small
  have zero := factor hk u (k*u)
  rw [sub_self] at zero
  have pos : 0≤5*(k*u)^2-2*u*(k*u)+u^2 := by
    nlinarith [sq_nonneg (k*u-u),sq_nonneg (k*u)]
  unfold quadratic at cap zero
  linarith [mul_le_mul_of_nonneg_right le pos]


theorem negative_above {k r : ℝ} (hk : root k)
    (hr : 0≤critical k) (gt : critical k<r) (u t : ℝ) (nz : u≠0 ∨ t≠0) :
    quadratic r u t < 0 := by
  have g : 0≤2*b+135*critical k := by unfold b;positivity
  have upper : quadratic (critical k) u t ≤ 0 := by
    rw [factor hk]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have positive : 0<5*t^2-2*u*t+u^2 := by
    by_cases h : t=0
    · have := sq_pos_of_ne_zero (nz.resolve_right (not_not.mpr h))
      rw [h]
      linarith
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (t-u)]
  unfold quadratic at upper ⊢
  linarith [mul_lt_mul_of_pos_right gt positive]

#print axioms negative_above
#print axioms excess
#print axioms factor
#print axioms center_wins

end RingLab.NineDesign

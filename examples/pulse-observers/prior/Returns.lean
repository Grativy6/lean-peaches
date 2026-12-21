import Frontier

/- A strict improvement over interpolation. Moving the ceiling a little
   has more value near the smallest admissible cap. -/
noncomputable section
namespace Returns
open Ceiling Frontier Change Support Basket Rival Gentle Ten ExamplePrice

def mix (t x y : ℝ) := (1-t)*x+t*y

theorem stays {t x y : ℝ} (p : 0 < t) (u : t < 1) (a : 0 < x) (b : 0 < y) :
    0 < mix t x y :=
  add_pos (mul_pos (sub_pos.mpr u) a) (mul_pos p b)

theorem interior {t x y : ℝ} (p : 0 < t) (u : t < 1) (lt : x < y) :
    x < mix t x y ∧ mix t x y < y := by
  unfold mix
  constructor <;> linarith [mul_pos p (sub_pos.mpr lt),mul_pos (sub_pos.mpr u) (sub_pos.mpr lt)]

theorem strict_line {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (ne : x ≠ a) :
    Support.slope a * (a-x) < cost x - cost a := by
  have eq : cost x - cost a - Support.slope a*(a-x) =
      (a-x)^2*(a+2*x)/(4*a^3*x^2) := by
    unfold cost Support.slope
    field_simp
    ring
  have z := sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)
  rw [← sub_pos,eq]
  positivity

theorem convex_cost {t x y : ℝ} (p : 0 < t) (u : t < 1) (a : 0 < x) (b : 0 < y) :
    cost (mix t x y) ≤ mix t (cost x) (cost y) := by
  have h := stays p u a b
  have l := mul_le_mul_of_nonneg_left (Support.line h a) (sub_nonneg.mpr u.le)
  have r := mul_le_mul_of_nonneg_left (Support.line h b) p.le
  unfold mix at l r ⊢
  linarith only [l,r]

theorem strict_cost {t x y : ℝ} (p : 0 < t) (u : t < 1)
    (a : 0 < x) (lt : x < y) :
    cost (mix t x y) < mix t (cost x) (cost y) := by
  have h := stays p u a (a.trans lt)
  have l := mul_lt_mul_of_pos_left (strict_line h a (interior p u lt).1.ne) (sub_pos.mpr u)
  have r := mul_le_mul_of_nonneg_left (Support.line h (a.trans lt)) p.le
  unfold mix at l r ⊢
  linarith only [l,r]

theorem convex_bill {t x y : ℝ} (p : 0 < t) (u : t < 1)
    (l : 0 < halfGap-x) (r : 0 < halfGap-y) :
    bill (mix t x y) ≤ mix t (bill x) (bill y) := by
  have a (w : ℝ) : bill w = 4*J*cost (halfGap-w) := by
    unfold bill cost
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have q := convex_cost p u l r
  rw [a,a x,a y, show halfGap - mix t x y = mix t (halfGap-x) (halfGap-y) by unfold mix;ring]
  have h := mul_le_mul_of_nonneg_left q (mul_pos (by norm_num : (0:ℝ)<4) Ten.noise_pos).le
  unfold mix at h ⊢
  linarith only [h]

theorem wave_linear (t a b x y : ℝ) :
    wave (mix t a b) (mix t x y) = mix t (wave a x) (wave b y) := by
  unfold wave mix
  ring

theorem strict_total {t a b x y : ℝ} (p : 0 < t) (u : t < 1) (xy : x < y)
    (ha : earlyOK a) (hb : earlyOK b) (hx : lateOK x) (hy : lateOK y) :
    total (mix t a b) (mix t x y) < mix t (total a x) (total b y) := by
  have l := mul_le_mul_of_nonneg_left
    (convex_cost p u (tail_pos.trans_le ha.1) (tail_pos.trans_le hb.1))
    (mul_pos Ten.price_pos ap).le
  have r := mul_lt_mul_of_pos_left (strict_cost p u (tail_pos.trans_le hx.1) xy)
    (mul_pos Ten.price_pos dp)
  have g := convex_bill p u (positive ha hx) (positive hb hy)
  unfold total fee
  rw [wave_linear]
  unfold mix at l r g ⊢
  linarith only [l,r,g]

variable (s : Bounds)

theorem monotone {x y : ℝ} (l : s.e ≤ x) (h : x ≤ y) :
    value s y ≤ value s x :=
  (optimal_value s (l.trans h)).2 _ (relax (optimal_value s l).1 h)

theorem strict_convex {x y t : ℝ} (l : s.e ≤ x) (lt : x < y) (r : y ≤ s.q)
    (p : 0 < t) (u : t < 1) :
    value s (mix t x y) < mix t (value s x) (value s y) := by
  have a := firstOK s x
  have b := firstOK s y
  have h := firstOK s (mix t x y)
  have ex := between s l (lt.le.trans r)
  have ey := between s (l.trans lt.le) r
  obtain ⟨j,k⟩ := interior p u lt
  have em := between s (l.trans j.le) (k.le.trans r)
  have ax := laterOK s x
  have by' := laterOK s y
  have hm := laterOK s (mix t x y)
  rw [ex] at ax
  rw [ey] at by'
  rw [em] at hm
  have lower := strict_total p u lt a b ax by'
  have lx := (spec s x).2
  have ly := (spec s y).2
  have lm := (spec s (mix t x y)).2
  rw [ex] at lx
  rw [ey] at ly
  rw [em] at lm
  rw [lx,ly,show mix t (B 3) (B 3) = B 3 by unfold mix;ring] at lower
  have d : first s (mix t x y) < mix t (first s x) (first s y) := by
    by_contra! bad
    rcases bad.eq_or_lt with same|less
    · rw [same,lm] at lower
      exact lt_irrefl _ lower
    have f := early_drop (stays p u (tail_pos.trans_le a.1) (tail_pos.trans_le b.1)) less h hm
    linarith only [f,lower,lm]
  unfold value
  rw [ex,ey,em,← wave_linear]
  unfold wave
  linarith only [mul_lt_mul_of_pos_left d ap]

theorem falling {x y : ℝ} (l : s.e ≤ x) (lt : x < y) (r : y ≤ s.q) :
    value s y < value s x := by
  have h := strict_convex s l lt r (by norm_num : (0:ℝ)<1/2) (by norm_num)
  obtain ⟨a,b⟩ := interior (by norm_num : (0:ℝ)<1/2) (by norm_num) lt
  have p := monotone s (l.trans a.le) b.le
  unfold mix at h p
  linarith only [h,p]

/-- For equal changes in the cap the earlier reduction is strictly larger. -/
theorem diminishing {h d : ℝ} (lo : s.e ≤ h) (step : 0 < d) (hi : h+2*d ≤ s.q) :
    value s (h+d) - value s (h+2*d) < value s h - value s (h+d) := by
  have a := strict_convex s lo (by linarith : h < h+2*d) hi
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  rw [show mix (1/2) h (h+2*d) = h+d by unfold mix;ring] at a
  unfold mix at a
  linarith

end Returns

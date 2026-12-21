import Gentle

/- Normalize the ripple to a fraction x of the exact collision radius.
   After the read, the motion can use B - Q/(1-x)^2. For the inverse
   square root law multiply this spare energy by x^2. -/
noncomputable section
namespace Hill
open Gentle Edges Set

def room (x : ℝ) := x^2 * (B 3 - bestBill/(1-x)^2)
def slope (x : ℝ) := B 3 * (1-x)^3 - bestBill
def fits (P x : ℝ) := 0 < x ∧ x < 1 ∧ P ≤ room x

theorem budget_pos : 0 < B 3 := by linarith [base_bounds.1]

theorem continuous {a b : ℝ} (b1 : b < 1) : ContinuousOn room (Icc a b) := by
  have h : ∀ x ∈ Icc a b, (1-x)^2 ≠ 0 :=
    fun _ hx => (sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hx.2 b1))).ne'
  unfold room
  exact (continuousOn_id.pow 2).mul (continuousOn_const.sub
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) h))

theorem falls {x y : ℝ} (lt : x < y) (hi : y < 1) : slope y < slope x := by
  have q := pow_lt_pow_left₀ (show 1-y < 1-x by linarith)
    (show 0 ≤ 1-y by linarith) (by decide : (3:ℕ) ≠ 0)
  unfold slope
  linarith only [mul_lt_mul_of_pos_left q budget_pos]

/-- Difference of two room values with denominators cleared. The sign
    of the first term suffices, since the second is strictly positive. -/
theorem identity {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    (room y-room x)*(1-y)^2*(1-x)^2 =
    ((y-x)*slope y)*(x*(1-y)+y*(1-x)) +
    B 3*(y-x)^2*(1-y)^2*(x*(1-y) + x*(1-x) + y*(1-x)) := by
  have p := sub_pos.mpr hx
  have q := sub_pos.mpr hy
  unfold room slope
  field_simp
  ring

theorem better {x y : ℝ} (xp : 0 < x) (hx : x < 1) (yp : 0 < y) (hy : y < 1)
    (ne : y ≠ x) (direction : 0 ≤ (y-x)*slope y) : room x < room y := by
  have a := sub_pos.mpr hx
  have b := sub_pos.mpr hy
  have c := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have d := budget_pos
  have u := mul_nonneg direction
    (show 0 ≤ x*(1-y)+y*(1-x) by positivity)
  have p : 0 < (room y-room x)*(1-y)^2*(1-x)^2 := by
    rw [identity hx hy]
    exact add_pos_of_nonneg_of_pos u (by positivity)
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left p (sq_nonneg _)) (sq_nonneg _))

theorem pivot_exists :
    ∃ s : ℝ, s ∈ Icc 0.0107005608 0.0107005609 ∧ slope s = 0 := by
  have c : Continuous slope := by unfold slope; fun_prop
  have l : 0 ≤ slope 0.0107005608 := by
    unfold slope
    linarith [base_bounds.1,Price.prices.2.2.2]
  have u : slope 0.0107005609 ≤ 0 := by
    unfold slope
    linarith [base_bounds.2.1,Price.prices.2.2.1]
  exact intermediate_value_Icc' (by norm_num : (0.0107005608:ℝ) ≤ 0.0107005609)
    c.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨u,l⟩)

def pivot := Classical.choose pivot_exists

theorem pivot_bounds : 0.0107005608 ≤ pivot ∧ pivot ≤ 0.0107005609 :=
  (Classical.choose_spec pivot_exists).1

theorem pivot_zero : slope pivot = 0 := (Classical.choose_spec pivot_exists).2

theorem peak : 0 < pivot ∧ pivot < 1 := by
  constructor <;> linarith [pivot_bounds.1,pivot_bounds.2]

theorem before {x y : ℝ} (xp : 0 < x) (xy : x < y) (yp : y ≤ pivot) : room x < room y := by
  have p : 0 ≤ slope y := by
    rcases yp.eq_or_lt with eq|lt
    · rw [eq,pivot_zero]
    · linarith [falls lt peak.2,pivot_zero]
  have h := yp.trans_lt peak.2
  exact better xp (xy.trans h) (xp.trans xy) h xy.ne' (mul_nonneg (sub_nonneg.mpr xy.le) p)

theorem after {x y : ℝ} (px : pivot ≤ x) (xy : x < y) (y1 : y < 1) : room y < room x := by
  have p : slope x ≤ 0 := by
    rcases px.eq_or_lt with eq|lt
    · rw [← eq,pivot_zero]
    · linarith [falls lt (xy.trans y1),pivot_zero]
  have h := peak.1.trans_le px
  exact better (h.trans xy) y1 h (xy.trans y1) xy.ne
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr xy.le) p)

theorem strict_peak {x : ℝ} (p : 0 < x) (h : x < 1) (ne : x ≠ pivot) :
    room x < room pivot :=
  better p h peak.1 peak.2 ne.symm (by rw [pivot_zero,mul_zero])

theorem value : room pivot = B 3*pivot^3 := by
  have eq : bestBill = B 3 * (1-pivot)^3 := (sub_eq_zero.mp pivot_zero).symm
  have l := sub_pos.mpr peak.2
  rw [room,eq]
  field_simp
  ring

end Hill

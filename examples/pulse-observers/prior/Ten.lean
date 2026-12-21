import Quiet

/- Index 0 is pulse 1. Levels in the old trace are dimensionless.
   The new vector v gives a signed radius in parts per billion on each
   closing. Entries away from the ten movements may be filled arbitrarily
   with any legal value. -/
noncomputable section
namespace Ten
open Gentle Reset Edges Reading Travel Leaky Drain ExamplePrice

def pp : ℝ := 0.000000001
def cost (v : ℝ) := 1/(4*v^2)
def tariff (v : ℕ → ℝ) (i : ℕ) := cost (v i)
def legal (v : ℕ → ℝ) := ∀ i, 0 < v i ∧ cost (v i) ≤ 65
def narrow (v : ℕ → ℝ) := ∀ i, v i ≤ 100
def cap (v : ℕ → ℝ) (i : ℕ) := min (v i) 100

def early (f : ℕ → ℝ) := speed^15*f 1 + speed^13*f 3 + speed^11*f 5 +
  speed^9*f 7 + speed^7*f 9 + speed^5*f 11 + speed^3*f 13
def late (f : ℕ → ℝ) := speed^2*f 14 + speed*f 15
def spread (v : ℕ → ℝ) := 576*early v + 24*late v + v 16
def spend (v : ℕ → ℝ) := unitPrice * (early (tariff v) + late (tariff v))
def halfGap := (right-left)/(2*pp)
def J := noise / pp^2
def bill (w : ℝ) := J / (halfGap-w)^2

theorem pp_pos : 0 < pp := by norm_num [pp]
theorem price_pos : 0 < unitPrice := by linarith [currency.1]
theorem speed_pos : 0 < speed := by norm_num [speed,Tubes.rate,Tubes.S,Cross.splitRate]
theorem noise_pos : 0 < J := by norm_num [J,pp,noise,kB]

theorem cost_nonneg (v : ℝ) : 0 ≤ cost v := by unfold cost; positivity

theorem from_money {c : ℝ} (p : 0 < c) : cost (0.5 / Real.sqrt c) = c := by
  rw [cost,div_pow,Real.sq_sqrt p.le]
  field_simp
  ring

theorem from_radius {v : ℝ} (p : 0 < v) : 0.5 / Real.sqrt (cost v) = v := by
  rw [show cost v = (0.5/v)^2 by unfold cost; field_simp;ring,
    Real.sqrt_sq (by positivity)]
  field_simp

theorem smaller {x y : ℝ} (p : 0 < x) (lt : x < y) : cost y < cost x :=
  div_lt_div_of_pos_left (by norm_num) (by positivity)
    (by nlinarith : 4*x^2 < 4*y^2)

theorem cap_pos {v : ℕ → ℝ} (hv : legal v) (i : ℕ) : 0 < cap v i :=
  lt_min (hv i).1 (by norm_num)

theorem cap_small (v : ℕ → ℝ) : narrow (cap v) := fun _ => min_le_right _ _

theorem untouched {v : ℕ → ℝ} (h : narrow v) : cap v = v := by
  funext i
  exact min_eq_left (h i)

theorem ledger (v : ℕ → ℝ) : credits (charged false (tariff v)) 16 = spend v := by
  norm_num [credits,charged,due,stroke,plan,spend,early,late]
  ring

theorem account (v : ℕ → ℝ) :
    credits (saved false 0 (fun _ => 3) (tariff v)) 16 = B 3 - spend v := by
  rw [net,sub_zero,cost_flat,ledger,B,total,Caps.power,add_zero]

theorem closed {v : ℕ → ℝ} (h : legal v) :
    Safe false 0 (fun _ => 3) (tariff v) := by
  intro i _
  unfold saved afterOpen charged tariff
  split <;> constructor <;> linarith [(h i).2]

theorem paid_iff {v : ℕ → ℝ} (h : legal v) (E : ℝ) :
    Paid false 0 (fun _ => 3) (tariff v) E ↔ E + spend v ≤ B 3 := by
  rw [Paid,account,and_iff_right (closed h),le_sub_iff_add_le]

theorem heat_bounds : 191590.4369 < halfGap ∧ halfGap < 191590.4371 ∧
    22415820872 < J ∧ J < 22415820874 := by
  obtain ⟨a,b,c,d⟩ := Price.levels
  unfold halfGap J
  norm_num [pp,noise,kB]
  constructor <;> linarith

end Ten

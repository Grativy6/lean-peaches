import Basket

/- A supporting line for both inverse-square bills. This gives a
   global certificate against all ten independently chosen prices. -/
noncomputable section
namespace Support
open Ten Basket ExamplePrice Gentle

def slope (a : ℝ) := 1/(2*a^3)
def rate (a : ℝ) := unitPrice*slope a/576
def tail := 1 / Real.sqrt 260

theorem tail_bounds : 0.0620173672 < tail ∧ tail < 0.0620173674 := by
  have pos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 260)
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 260)
  rw [tail,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> nlinarith

theorem tail_pos : 0 < tail := by linarith [tail_bounds.1]

theorem last_paid : cost tail = 65 := by
  rw [cost,tail,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem minimum {x : ℝ} (p : 0 < x) (c : cost x ≤ 65) : tail ≤ min x 100 := by
  refine le_min (le_of_not_gt ?_) (by linarith [tail_bounds.2])
  intro h
  exact (smaller p h).not_ge (by rw [last_paid];exact c)

theorem line {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    slope a * (a-x) ≤ cost x - cost a := by
  have eq : cost x - cost a - slope a*(a-x) =
      (a-x)^2*(a+2*x)/(4*a^3*x^2) := by
    unfold cost slope
    field_simp
    ring
  rw [← sub_nonneg,eq]
  positivity

theorem even_huge {a x : ℝ} (p : 0 < a) (small : a ≤ 2) (h : 0 < x) :
    slope a * (a-min x 100) ≤ cost x - cost a := by
  rcases le_total x 100 with lo|hi
  · rw [min_eq_left lo]
    exact line p h
  · rw [min_eq_right hi]
    have t : slope a * (a-100) ≤ -cost a := by
      unfold slope cost
      field_simp
      linarith
    linarith [cost_nonneg x]

theorem steep {a : ℝ} (p : 0 < a) (s : a ≤ 0.36) :
    0.000007 < rate a := by
  have l := (Leaky.currency).1
  have k := pow_le_pow_left₀ p.le s 3
  unfold rate slope
  field_simp
  linarith

theorem meter_slope {w : ℝ} (h : w ≤ 1500) :
    4*J*slope (halfGap-w) < 0.000007 := by
  have p : (190000:ℝ) ≤ halfGap-w := by linarith [heat_bounds.1]
  have a : 0 < halfGap-w := by linarith
  have r := pow_le_pow_left₀ (by norm_num) p 3
  unfold slope
  field_simp
  linarith [heat_bounds.2.2.2]

theorem meter_limit {x w : ℝ} (lo : x < w) (hi : w ≤ 1500) :
    bill w - bill x < 0.000007 * (w-x) := by
  have p : 0 < halfGap-w := by linarith [heat_bounds.1]
  have t := line p (show 0 < halfGap-x by linarith)
  have l (a : ℝ) : bill a = 4*J*cost (halfGap-a) := by
    unfold bill cost
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [l,l]
  have q := mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) Ten.noise_pos.le)
  linarith only [q,mul_lt_mul_of_pos_right (meter_slope hi) (sub_pos.mpr lo)]

def A := early (fun _ => 1)
def D := late (fun _ => 1)
def plan (a b : ℝ) (i : ℕ) :=
  if i = 16 then tail else if i = 14 ∨ i = 15 then b else a

def wave (a b : ℝ) := 576*A*a + 24*D*b + tail
def fee (a b : ℝ) := unitPrice * (A * cost a + D * cost b)
def total (a b : ℝ) := fee a b + bill (wave a b)

theorem weights : 6.96289002428 < A ∧ A < 6.96289002429 ∧
    1.99822809898 < D ∧ D < 1.99822809899 ∧
    0.00059744197407 < unitPrice ∧ unitPrice < 0.00059744197408 := by
  norm_num [A,D,early,late,Drain.speed,Tubes.rate,Tubes.S,Cross.splitRate,
    unitPrice,mc2,Rhythm.lo]

theorem shape (a b : ℝ) :
    spread (plan a b) = wave a b ∧ spend (plan a b) = fee a b := by
  norm_num [spread,spend,plan,early,late,wave,fee,A,D,tariff]
  ring_nf
  simp

theorem legitimate {a b : ℝ} (la : tail ≤ a) (lb : tail ≤ b) :
    legal (plan a b) := by
  have h {x : ℝ} (l : tail ≤ x) : 0 < x ∧ cost x ≤ 65 := by
    refine ⟨tail_pos.trans_le l,?_⟩
    rcases l.eq_or_lt with e|e
    · rw [← e,last_paid]
    · exact (smaller tail_pos e).le.trans last_paid.le
  intro i
  unfold plan
  split
  · exact h le_rfl
  · split
    · exact h lb
    · exact h la

theorem within {a b : ℝ} (ua : a ≤ 2) (ub : b ≤ 2) : narrow (plan a b) := by
  intro i
  unfold plan
  split
  · linarith [tail_bounds.2]
  · split <;> linarith

theorem attainable {a b : ℝ} (la : tail ≤ a) (lb : tail ≤ b) (ua : a ≤ 2) (ub : b ≤ 2)
    (hi : wave a b ≤ 1500) (endp : total a b = B 3) :
    reads (plan a b) ∧ covers (plan a b) (wave a b) := by
  obtain ⟨h,k⟩ := shape a b
  have g := within ua ub
  refine ⟨sufficient (legitimate la lb) g (by rw [h];linarith [heat_bounds.1]) ?_,
    h ▸ covers_all g⟩
  rw [k,h]
  exact endp.le

end Support

import Payout

/- A different question for the same final level. These comparisons
   assume a nondisturbing first sample. We charge both comparisons. -/
noncomputable section
namespace Which
open Skip Tracks Reflow Payout ExamplePrice Tubes

def interval (m : Mask) (x : ℝ) :=
  match m.no15,m.no16 with
  | true,false  => 0.329 < x ∧ x < 0.330
  | false,false => 0.417 < x ∧ x < 0.418
  | false,true  => 1.023 < x ∧ x < 1.024
  | true,true   => 1.027 < x ∧ x < 1.028

theorem ranges {m : Mask} {j : Bool} {x : ℝ}
    (h : holds (band m j) x) : interval m x := by
  obtain ⟨l,u⟩ := h
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases j <;>
    norm_num [band,interval,S] at l u ⊢ <;> constructor <;> linarith

def high (x : ℝ) := decide (0.7 < x)
def mark (y : Bool) : ℝ := if y then 1.0255 else 0.37
def low (x : ℝ) := decide (x < mark (high x))
def read (x : ℝ) : Mask := ⟨decide (high x ≠ low x),high x⟩

def margin (x t : ℝ) := 0.001 ≤ |x-t|

theorem first {x : ℝ} (m : Mask) (h : interval m x) :
    high x = m.no16 ∧ margin x 0.7 := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [interval,high,margin,le_abs] at h ⊢ <;>
    constructor <;> first | linarith | left;linarith | right;linarith

theorem second {x : ℝ} (m : Mask) (h : interval m x) :
    low x = decide (m.no15 ≠ m.no16) ∧ margin x (mark (high x)) := by
  rw [low,(first m h).1]
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [interval,mark,margin,le_abs] at h ⊢ <;>
    constructor <;> first | linarith | left;linarith | right;linarith

theorem decode {x : ℝ} (m : Mask) (h : interval m x) : read x = m := by
  rw [read,(first m h).1,(second m h).1]
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- Double the single-comparison noise allowance. -/
theorem priced {x t : ℝ} (h : margin x t) :
    2*noise ≤ 0.05 * (x-t)^2 := by
  have q := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at q
  norm_num [noise,kB]
  linarith

theorem affordable (m : Mask) (j : Bool) {t z : ℕ → ℝ}
    (ht : Travel.permitted t) (hz : errors 500 z) :
    let x := endLevel m j t z
    read x = m ∧ 0.05+0.05 ≤ Payout.funds one m j t z ∧
    2*noise ≤ 0.05 * (x-0.7)^2 ∧ 2*noise ≤ 0.05 * (x-mark (high x))^2 := by
  have box := ranges (path m j ht hz).2
  refine ⟨decode m box,?_,priced (first m box).2,priced (second m box).2⟩
  rw [wallet m j ht hz]
  linarith [floor_budget m]

theorem no_separator {a b c : ℝ} (l : interval only15 a)
    (m : interval normal b) (u : interval both c) (k : ℝ) (f : Bool → Bool)
    (x : f (decide (k < a)) = true)
    (y : f (decide (k < b)) = false)
    (z : f (decide (k < c)) = true) : False := by
  change 0.329 < a ∧ a < 0.330 at l
  change 0.417 < b ∧ b < 0.418 at m
  change 1.027 < c ∧ c < 1.028 at u
  by_cases p : k < b
  · rw [decide_eq_true p] at y
    rw [decide_eq_true (by linarith [m.2,u.1] : k < c)] at z
    exact Bool.noConfusion (y.symm.trans z)
  · rw [decide_eq_false p] at y
    rw [decide_eq_false (by linarith [l.2,m.1] : ¬ k < a)] at x
    exact Bool.noConfusion (y.symm.trans x)

/-- No relabeling of a single ordered threshold can reveal skip 15,
    even on one source at the nominal settings. -/
theorem one_cut_fails :
    ¬ ∃ (k : ℝ) (label : Bool → Bool),
      ∀ m : Mask, label (decide (k < quiet m false)) = m.no15 := by
  rintro ⟨k,f,h⟩
  have r (m : Mask) : interval m (quiet m false) := ranges (path m false centered calm).2
  exact no_separator (r only15) (r normal) (r both) k f (h only15) (h normal) (h both)

end Which

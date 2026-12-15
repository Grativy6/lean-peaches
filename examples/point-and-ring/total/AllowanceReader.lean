import AllowanceBand

/-! An exact integer decision and its inverse. Missing count is a
universal quantifier over this sufficient test for finite caps. -/
namespace RingLab.Allowance
open RingLab.PressureMoments RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.FiniteWidth

def bill (p d : ℕ) := p + 2*d
def free (p d : ℕ) := 995499 - 150*bill p d - d
def price (p d : ℕ) := 21747000 * bill p d
def fits (n p d : ℕ) := decide (bill p d ≤ 400 ∧ (n+1)*price p d ≤ free p d ^ 2)
def covers (p d : ℕ) (cap : Option ℕ) :=
  match cap with
  | none => decide (bill p d = 0)
  | some n => fits n p d

def supplied (F : World) (cap : Option ℕ) : Prop :=
  match cap with
  | none => True
  | some n => AtMost n F.val

theorem paid {p d n : ℕ} (ready : fits n p d = true) :
    (p:ℝ)+2*d ≤ 400 ∧
    21747000*((n:ℝ)+1)*(p+2*d) ≤ margin (p+2*d) d ^ 2 := by
  rw [fits,decide_eq_true_eq] at ready
  obtain ⟨lim,total⟩ := ready
  have size : 150*bill p d + d ≤ 995499 := by unfold bill at *;omega
  have lift : (free p d:ℝ) = margin (p+2*d) d := by
    rw [free,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    unfold margin bill
    push_cast
    ring
  constructor
  · unfold bill at lim;exact_mod_cast lim
  rw [←lift,show 21747000*((n:ℝ)+1)*(p+2*d)=
      ((n:ℝ)+1)*(21747000*(p+2*d)) by ring]
  unfold price bill at total
  exact_mod_cast total

theorem zero_works (n : ℕ) {p d : ℕ} (h : bill p d = 0) : fits n p d = true := by
  simp [fits,price,h]

theorem all_caps (p d : ℕ) :
    covers p d none = true ↔ ∀ n, fits n p d = true := by
  simp only [covers,decide_eq_true_eq]
  refine ⟨fun h n => zero_works n h,fun h => ?_⟩
  by_contra w
  have one : 1 ≤ price p d := by unfold price; omega
  have b := h (free p d ^ 2)
  rw [fits,decide_eq_true_eq] at b
  have low := Nat.mul_le_mul_left (free p d ^ 2 + 1) one
  omega

theorem guarantees {F : World} {p d : ℕ} {cap : Option ℕ}
    (meter : reading 1 F ≤ (1+(p:ℝ)/1000000)/256)
    (rotation : (1-(d:ℝ)/1000000)/16 ≤ record 1 3 F)
    (source : supplied F cap) (ok : covers p d cap = true) : Located F := by
  have use (n : ℕ) (a : AtMost n F.val) (b : fits n p d = true) :=
    metered (by positivity) (by positivity) (paid b).1 meter rotation a (paid b).2
  cases cap with
  | some n => exact use n source ok
  | none =>
    obtain ⟨ι,fi,c,a,h,r⟩ := F.property
    exact use (Fintype.card ι) ⟨ι,fi,c,a,le_rfl,h,r⟩ ((all_caps p d).mp ok _)

theorem cap_range {p d : ℕ} (low : 0 < bill p d) (limit : bill p d ≤ 400) (n : ℕ) :
    fits n p d = true ↔ n < free p d ^ 2 / price p d := by
  have pos : 0 < price p d := by unfold price;positivity
  rw [fits,decide_eq_true_eq,and_iff_right limit,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le pos]

theorem ten (n : ℕ) : fits n 10 10 = true ↔ n ≤ 1504 := by
  rw [cap_range (by decide) (by decide)]
  norm_num [free,bill,price]
  omega

theorem one (n : ℕ) : fits n 1 0 = true ↔ n ≤ 45555 := by
  rw [cap_range (by decide) (by decide)]
  norm_num [free,bill,price]
  omega

theorem records :
    covers 0 0 none = true ∧ covers 1 0 none = false ∧
    covers 10 10 (some 1504) = true ∧ covers 10 10 (some 1505) = false ∧
    covers 9 10 (some 1505) = true ∧ covers 10 9 (some 1505) = true ∧
    covers 1 0 (some 45555) = true ∧ covers 1 0 (some 45556) = false := by decide

end RingLab.Allowance

import Horner
namespace Window.Turn

-- A rational enclosure for the p-th root, stated with integers.
-- F is the polynomial part. The endpoints are F(x)+l/x^d and F(x)+u/x^d.
def Inside (k p d : ℕ) (F : Tape) (l u x : ℤ) :=
  0<x^d*value x F+l ∧
  (x^d*value x F+l)^p < x^(d*p)*poly k x ∧
  x^(d*p)*poly k x < (x^d*value x F+u)^p

def edge (F : Tape) (d : ℕ) (u : ℤ) := sum (liftX d F) [u]

def check (k p d : ℕ) (F : Tape) (l u b : ℤ) :=
  let target := liftX (d*p) (original k)
  passes b (edge F d l) &&
    passes b (minus target (power (edge F d l) p)) &&
    passes b (minus (power (edge F d u) p) target)

theorem edge_value (F : Tape) (d : ℕ) (u x : ℤ) :
    value x (edge F d u)=x^d*value x F+u := by
  simp only [edge,sum_value,lift_value,value,mul_zero,add_zero]

theorem checked {k p d : ℕ} {F : Tape} {l u b x : ℤ}
    (ok : check k p d F l u b=true) (lo : 0≤b) (big : b≤x) :
    Inside k p d F l u x := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨a,c⟩,e⟩ := ok
  have g := above lo big a
  have f := above lo big c
  have h := above lo big e
  rw [edge_value] at g
  rw [minus_value,lift_value,original_value,power_value,edge_value,sub_pos] at f
  rw [minus_value,power_value,edge_value,lift_value,original_value,sub_pos] at h
  exact ⟨g,f,h⟩

def line : Tape := [0,1]
theorem line_value (x : ℤ) : value x line=x := by simp [line,value]

def second : Tape := [35,0,1]
def fourth : Tape := [190393,6720,70,0,1]
def eighth : Tape := [57444510641,5648791680,284569900,11047680,385686,13440,140,0,1]

end Window.Turn

import PressureAllowance

/-! The same condition in whole parts per million. A false test means
this certificate is out of range. It is not a counterexample to Located. -/
namespace RingLab.WidthReader
open RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.FiniteWidth

def used (n p d : ℕ) := (n+1)*(p+2*d)
def fits (n p d : ℕ) := decide (used n p d ≤ 446)

theorem translate (n p d : ℕ) :
    fits n p d = true ↔ ((n:ℝ)+1)*(p/1000000 + 2*(d/1000000)) ≤ 446/1000000 := by
  rw [fits, decide_eq_true_eq]
  have eq : ((n:ℝ)+1)*(p/1000000 + 2*(d/1000000)) = (used n p d:ℝ) / 1000000 := by
    unfold used
    push_cast
    ring
  rw [eq, div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast Iff.rfl

theorem pressure_turn_ppm {F : World} {n p d : ℕ}
    (cap : AtMost n F.val)
    (pressure : reading 1 F ≤ (1+(p:ℝ)/1000000)/256)
    (turn : (1-(d:ℝ)/1000000)/16 ≤ record 1 3 F)
    (allow : fits n p d = true) : Located F :=
  tighter cap pressure turn ((translate n p d).mp allow)

theorem max_common_error (n k : ℕ) :
    fits n k k = true ↔ k ≤ 446 / (3*(n+1)) := by
  rw [fits,decide_eq_true_eq, Nat.le_div_iff_mul_le (by omega),
      used,show (n+1)*(k+2*k)=k*(3*(n+1)) by ring]

theorem ten_ppm (n : ℕ) : fits n 10 10 = true ↔ n ≤ 13 := by
  rw [fits,decide_eq_true_eq,used]
  omega

theorem thirteen {F : World} (cap : AtMost 13 F.val)
    (pressure : reading 1 F ≤ 1.00001/256)
    (turn : 0.99999/16 ≤ record 1 3 F) : Located F := by
  refine pressure_turn_ppm (p:=10) (d:=10) cap ?_ ?_ (by decide)
  · convert pressure using 1; norm_num
  convert turn using 1; norm_num

theorem boundary : fits 13 10 10 = true ∧ fits 14 10 10 = false ∧
    fits 14 9 10 = true ∧ fits 14 10 9 = true := by decide

end RingLab.WidthReader

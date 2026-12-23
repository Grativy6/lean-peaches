import ThresholdsHere
namespace Window.Turn

-- Cross multiplication eliminates the roots. Nothing is rounded.
theorem compare {k p d : ℕ} {F : Tape} {l u x y q : ℤ}
    (power : 0<p) (pos : 0<x) (late : x<y) (step : 2≤q) (ordered : l≤u)
    (a : Inside k p d F l u x) (b : Inside k p d F l u y)
    (eq : poly k y=q^p * poly k x) :
    q*y^d*l-x^d*u < x^d*y^d*(value y F-q*value x F) ∧
    x^d*y^d*(value y F-q*value x F) < q*y^d*u-x^d*l := by
  have yp := pos.trans late
  have qp : 0<q := by omega
  have ax := mul_pos (mul_pos qp (pow_pos yp d)) a.1
  have ay := mul_pos (pow_pos pos d) b.1
  have xu : 0<x^d*value x F+u := a.1.trans_le (by omega)
  have yu : 0<y^d*value y F+u := b.1.trans_le (by omega)
  have same : (q*y^d)^p*(x^(d*p)*poly k x)=(x^d)^p*(y^(d*p)*poly k y) := by
    rw [eq,mul_pow,←pow_mul,←pow_mul]
    ring
  have first := (mul_lt_mul_of_pos_left a.2.1 (pow_pos (mul_pos qp (pow_pos yp d)) p)).trans
    (same.trans_lt (mul_lt_mul_of_pos_left b.2.2 (pow_pos (pow_pos pos d) p)))
  have second := (mul_lt_mul_of_pos_left b.2.1 (pow_pos (pow_pos pos d) p)).trans
    (same.symm.trans_lt (mul_lt_mul_of_pos_left a.2.2 (pow_pos (mul_pos qp (pow_pos yp d)) p)))
  rw [←mul_pow,←mul_pow] at first second
  have v := (pow_lt_pow_iff_left₀ ax.le (mul_pos (pow_pos pos d) yu).le power.ne').mp first
  have w := (pow_lt_pow_iff_left₀ ay.le (mul_pos (mul_pos qp (pow_pos yp d)) xu).le power.ne').mp second
  constructor
  · linarith only [v]
  · linarith only [w]

-- The same theorem handles either side of an integer approximation.
-- The gap is positive in the direction of the correction and a multiple
-- of every common divisor of the integer parts.
theorem positive_gap {d : ℕ} {l u x y q a b : ℤ}
    (pos : 0<x) (late : x<y) (step : 2≤q)
    (low : 0<l) (close : u≤2*l)
    (left : q*y^d*l-x^d*u < x^d*y^d*(b-q*a))
    (right : x^d*y^d*(b-q*a) < q*y^d*u-x^d*l) :
    0 < b-q*a ∧ x^d*(b-q*a) < q*u := by
  have yp := pos.trans late
  have l₁ : x^d*u ≤ q*y^d*l := calc
    _ ≤ x^d*(2*l) := mul_le_mul_of_nonneg_left close (pow_nonneg pos.le _)
    _ = 2*x^d*l := by ring
    _ ≤ q*y^d*l := mul_le_mul_of_nonneg_right
      (mul_le_mul step (pow_le_pow_left₀ pos.le late.le d) (pow_nonneg pos.le _) (by omega)) low.le
  have high := lt_of_le_of_lt (sub_nonneg.mpr l₁) left
  have small := sub_lt_self (q*y^d*u) (mul_pos (pow_pos pos d) low)
  refine ⟨pos_of_mul_pos_right high (mul_nonneg (pow_nonneg pos.le _) (pow_nonneg yp.le _)),?_⟩
  apply lt_of_mul_lt_mul_left _ (pow_nonneg yp.le d)
  linarith only [right,small]

end Window.Turn

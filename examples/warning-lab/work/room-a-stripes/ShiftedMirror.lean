import FineMotion

noncomputable section
namespace Stripes.Continue
open Center Density Moments Run Reflection

variable {k l a d p n N y m : ℕ}

def multiplierAt (a d y : ℕ) : ℚ :=
  (2:ℚ)^d*2^d*2/((a:ℚ)+2^d*y-2)

def residue (k l a d y : ℕ) : ℚ :=
  (l:ℚ)+k-1+2^d - y*(l-k:ℚ)*(l+k-1-((a:ℚ)-2))/((a:ℚ)-2)

theorem sign (g : Shape a n p) (pair : Paired a m k l) (high : p+2 ≤ m) :
    Exact ((l:ℚ)-k) 0 ∧ High ((l:ℚ)+k-1-((a:ℚ)-2)) m := by
  have almost : High ((l:ℚ)+k-1-((a:ℚ)-2)) m := by
    cases a with
    | zero => have := g.size;omega
    | succ a =>
      have h := high_int.mpr pair.high
      convert h using 1
      push_cast;ring
  have even := g.even
  have big := g.size
  have par : (k+l)%2=(a-1)%2 := pair.reduce (by omega : 1 ≤ m)
  have odd : ¬(2:ℤ) ∣ (l:ℤ)-k := by omega
  exact ⟨by simpa using of_order (OrderTwo.unit odd),almost⟩

theorem residue_high (t : Transfer k a n p d) (pair : Paired a m k l)
    (high : p+2 ≤ m) (odd : Odd y) : High (residue k l a d y) 2 := by
  have late := t.terms.1
  have gap := t.shape.gap
  obtain ⟨sgn,move⟩ := sign t.shape pair high
  have sum := move.of_le (by omega : (2:ℤ) ≤ m)
  have top := sum.add (t.shape.two.high.of_le (by omega))
  rw [sub_add_cancel] at top
  have shift : High ((2:ℚ)^d) 2 := by
    have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
    exact power.high.of_le (by omega)
  have bottom := (((odd_price odd).mul sgn).high.mul move).div t.shape.two
  exact (top.add shift).sub (bottom.of_le (by omega))

theorem multiplier_price (t : Transfer k a n p d) (y : ℕ) :
    Exact (multiplierAt a d y) ((baseOrder d p:ℤ)+2) := by
  have top : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have last : Exact (2:ℚ) 1 := by simpa using of_order (OrderTwo.pow 1)
  have two : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using t.shape.two
  have less := t.terms.2.1
  have result := ((top.mul top).mul last).div (shifted two less y)
  rw [Nat.cast_ofNat] at result
  unfold multiplierAt
  convert result using 1
  unfold baseOrder
  omega

theorem identity (t : Transfer k a n p d) (l y : ℕ) :
    2^d*response l (2^d+l) a d y - 2^d*2^d*y*(response k l a d y/((a:ℚ)-2)) =
      multiplierAt a d y * ((1-(y:ℚ))*(l-k:ℚ)+residue k l a d y) := by
  have nz := t.shape.two.ne
  have two : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using t.shape.two
  have right := (shifted two t.terms.2.1 y).ne
  rw [Nat.cast_ofNat] at right
  simp only [response,multiplierAt,residue,two_value]
  push_cast
  field_simp
  ring

/-- At the next address, translating the reflected input by 2^d
    cancels the leading change on the left and doubles it on the right. -/
theorem precise_move (t : Transfer k a n p d)
    (pair : Paired a (precision a (Run.cost k a) d) k l) (large : a ≤ l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) (odd : Odd y) :
    High (read (2^d+l) a d N y - read k a d N y -
      multiplierAt a d y * ((1-(y:ℚ))*(l-k:ℚ))) ((baseOrder d p:ℤ)+4) := by
  have room : p+2 ≤ precision a (Run.cost k a) d := by have := t.terms.2.1;unfold precision;omega
  have copy := t.reflect (pair.reduce (by unfold precision;omega : d ≤ precision a (Run.cost k a) d))
  have first := ordinary_move copy cover short odd
  have second := mirror_move t pair large cover short odd
  have tail := (multiplier_price t y).high.mul (residue_high t pair room odd)
  convert (first.add second).add (tail.of_le (by omega)) using 1
  linear_combination identity t l y

end Stripes.Continue

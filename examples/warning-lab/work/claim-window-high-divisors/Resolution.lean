import InsideSlope
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r x y e : ℕ}

theorem cast_same (d v w : ℕ) : (2:R)^d∣(v:R)-w ↔ v≡w [MOD 2^d] := by
  rcases le_total v w with h|h
  · rw [Nat.modEq_iff_dvd' h,←cast_dvd,Nat.cast_sub h,←neg_sub,dvd_neg]
  · rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' h,←cast_dvd,Nat.cast_sub h]

def tied (u r x y d : ℕ) :=
  y*ways (row u x) (allowance u r) ≡ x*ways (row u y) (allowance u r) [MOD 2^d]

instance (u r x y d : ℕ) : Decidable (tied u r x y d) := by unfold tied;infer_instance

theorem resolution (lo : 2≤u) (cap : 2*r≤2^u) (ox : Odd x) (oy : Odd y)
    (change : Reacts u r x y e) (d : ℕ) :
    tied u r x y (u+e+d) ↔ x≡y [MOD 2^d] := by
  obtain ⟨z,oz,H⟩ := from_two lo cap ox.pos oy.pos change
  have o := ((Block.One.ofOdd ox).mul (Block.One.ofOdd oy)).mul oz
  rw [tied,←cast_same,←cast_same,Nat.cast_mul,Nat.cast_mul,H,
    show (2:R)^(u+e)*x*y*((x:R)-y)*z=2^(u+e)*(((x:R)-y)*(x*y*z)) by ring,
    pow_add (2:R) (u+e),mul_dvd_mul_iff_left (pow_ne_zero _ two_ne),o.cancel]

def splitAtBit (a b e : ℕ) := a≡b [MOD 2^e] ∧ ¬a≡b [MOD 2^(e+1)]

theorem exact_bit (lo : 2≤u) (cap : 2*r≤2^u) (ox : Odd x) (oy : Odd y)
    (change : Reacts u r x y e) (d : ℕ) :
    splitAtBit (y*ways (row u x) (allowance u r)) (x*ways (row u y) (allowance u r))
       (u+e+d) ↔ splitAtBit x y d := by
  change tied u r x y (u+e+d) ∧ ¬tied u r x y (u+e+d+1) ↔ _
  rw [add_assoc (u+e),resolution lo cap ox oy change,resolution lo cap ox oy change]
  rfl

theorem regular_iff (hi : t+3≤u) (depth : HasDepth r t) (cap : 2*r≤2^u)
    (ox : Odd x) (oy : Odd y) (d : ℕ) :
    splitAtBit (y*ways (row u x) (allowance u r)) (x*ways (row u y) (allowance u r))
       (u+2*t+d) ↔ splitAtBit x y d :=
  exact_bit (by omega) cap ox oy (regular hi depth cap (even_pair ox oy)) d

end Window.High

import Universal
import Mathlib.Analysis.Real.Sqrt
namespace Window.Witness

-- Complete the square, retaining the sign condition imposed by Nat subtraction.
theorem completed (P R L C : ℕ) :
    4*(P+R)*C < (R-L)^2 ↔ L+2*C+(4*C*(P+L+C)).sqrt < R := by
  by_cases lo : L+2*C≤R
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.add_lt_add_iff_left,Nat.sqrt_lt,show L+2*C+t-L=2*C+t by omega]
    constructor <;> intro h <;> nlinarith
  have a := Nat.mul_le_mul (show R-L≤R from Nat.sub_le _ _) (by omega : R-L≤2*C)
  exact iff_of_false (by nlinarith) (by omega)

def left (k e u : ℕ) := (e+1)*k*(u+3+entry k*k)
def right (k e : ℕ) := (e+1)*k*entry k*(k+1)
def squareCost (x y : ℕ) := x+y+(4*x*y).sqrt

theorem square_price (k e u a : ℕ) :
    Pass k e u a ↔ squareCost (left k e u) (right k e) < 2*e*a := by
  have b : bill k e u + 2*fixedPart k e = left k e u + right k e := by
    unfold bill fixedPart left right
    ring
  have h : 4*fixedPart k e*((e+1)*(u+3)+bill k e u+fixedPart k e) =
      4*left k e u*right k e := by
    unfold bill fixedPart left right
    ring
  rw [Pass,lead,linearPart,completed,b,h,squareCost]

def minimum (k e u : ℕ) := squareCost (left k e u) (right k e)/(2*e)+1

theorem pay_iff {e : ℕ} (he : 0<e) (k u a : ℕ) : Pass k e u a ↔ minimum k e u≤a := by
  rw [square_price,minimum,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega : 0<2*e),Nat.mul_comm a]

theorem price_iff {k e : ℕ} (hk : 3≤k) (he : 2≤e) (u a : ℕ) :
    (∃ N, ∀ v≥N, Possible k e u a v) ↔ minimum k e u≤a :=
  (unbounded_iff k e u a hk he).trans (pay_iff (by omega) k u a)

-- The same strict comparison as three lengths. Square roots are for
-- interpretation only. The executable minimum above is integer arithmetic.
theorem lengths (x y r : ℕ) :
    squareCost x y < r ↔ Real.sqrt x + Real.sqrt y < Real.sqrt r := by
  have bound : Real.sqrt (4*(x:ℝ)*y) = 2*Real.sqrt x*Real.sqrt y := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
    norm_num
  have comp : Real.sqrt x + Real.sqrt y < Real.sqrt r ↔
      (x:ℝ)+y+Real.sqrt (4*(x:ℝ)*y)<r := by
    rw [←Real.sqrt_sq (show 0≤Real.sqrt x+Real.sqrt y by positivity),
        Real.sqrt_lt_sqrt_iff (by positivity),add_sq,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity),bound]
    ring_nf
  rw [comp,squareCost]
  by_cases h : x+y≤r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_lt_add_iff_left,Nat.sqrt_lt,Nat.cast_add,Nat.cast_add,add_lt_add_iff_left,
        Real.sqrt_lt (by positivity) (by positivity),sq]
    norm_cast
  · have ge : (r:ℝ) < (x:ℝ)+y := by exact_mod_cast (lt_of_not_ge h)
    exact iff_of_false (by omega) (by linarith [Real.sqrt_nonneg (4*(x:ℝ)*y)])

theorem triangle_test (k e u a : ℕ) :
    Pass k e u a ↔ Real.sqrt (left k e u) + Real.sqrt (right k e) <
      Real.sqrt ((2*e*a:ℕ):ℝ) := (square_price _ _ _ _).trans (lengths _ _ _)

end Window.Witness

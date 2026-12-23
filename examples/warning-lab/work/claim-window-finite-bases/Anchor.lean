import SquareChart
import AnyLimit

namespace Window.Menu
open Window.K Window.Binary Window.Turn Window.Fold

def linearPart : Poly → ℕ
  | [] => 0
  | _::t => eval 0 t

def slope (a k : ℕ) := linearPart (build a k).1
def coeffs (a k : ℕ) : Tape := (build a k).1.map Nat.cast

theorem linear_plus (x y : Poly) : linearPart (plus x y) = linearPart x+linearPart y := by
  cases x with
  | nil => simp [linearPart,plus]
  | cons i x =>
    cases y with
    | nil => simp [linearPart,plus]
    | cons j y => exact eval_plus _ _ _

theorem linear_scale (c : ℕ) (x : Poly) : linearPart (scale c x)=c*linearPart x := by
  cases x with
  | nil => simp [Binary.scale,linearPart]
  | cons i x => exact eval_scale _ _ _

theorem increasing (a k : ℕ) (pos : 0<k) : 0<slope a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [slope,build,linearPart,linear,Binary.scale,eval,plus]
    | succ j =>
      have h := ih (Nat.succ_pos _)
      unfold slope at h ⊢
      rw [build]
      simp only [linear_plus,linear_scale]
      exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) h) _

theorem cast_poly (x : ℕ) (t : Poly) : value x (t.map Nat.cast) = (eval x t:ℤ) := by
  induction t with
  | nil => simp [value,eval]
  | cons i t ih => rw [List.map_cons,value,ih,eval];push_cast;rfl

theorem cast_slope (t : Poly) : slopeAt 0 (t.map Nat.cast)=(linearPart t:ℤ) := by
  cases t with
  | nil => simp [slopeAt,linearPart]
  | cons i t =>
    rw [List.map_cons,slopeAt,zero_mul,add_zero,linearPart]
    exact cast_poly 0 t

theorem polynomial (a k x : ℕ) (h : k≤a) :
    value x (coeffs a k)=(factorial k:ℤ)*ways (a+x) k := by
  rw [coeffs,cast_poly,(build_sound a x k h).1]
  push_cast
  rfl

theorem around (a k x : ℕ) (h : k≤a) :
    (factorial k:ℤ)*ways (a+x) k =
      (factorial k:ℤ)*ways a k + slope a k*(x:ℤ) + rest 0 x (coeffs a k)*(x:ℤ)^2 := by
  have c := expand (coeffs a k) 0 x
  have g := polynomial a k 0 h
  have u : slopeAt 0 (coeffs a k)=(slope a k:ℤ) := cast_slope _
  rw [Nat.cast_zero,add_zero] at g
  rwa [zero_add,polynomial a k x h,g,u] at c

end Window.Menu

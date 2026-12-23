import StepUnit
import Horner

namespace Window.Fold
open Window.Turn

-- For E(c+x) peel off the value, the linear term and then x².
def slopeAt (c : ℤ) : Tape → ℤ
  | [] => 0
  | _::t => value c t + c*slopeAt c t

def rest (c x : ℤ) : Tape → ℤ
  | [] => 0
  | _::t => slopeAt c t + (c+x)*rest c x t

theorem expand (t : Tape) (c x : ℤ) :
    value (c+x) t = value c t + slopeAt c t*x + rest c x t*x^2 := by
  induction t with
  | nil => simp [value,slopeAt,rest]
  | cons h t ih => rw [value,ih,value,slopeAt,rest];ring

theorem stable_value (t : Tape) : Stable (fun x => value x t) := by
  intro q x y e
  induction t with
  | nil => exact Int.ModEq.refl _
  | cons h t ih => exact (e.mul ih).add_left _

theorem stable_slope (t : Tape) : Stable (fun x => slopeAt x t) := by
  intro q x y e
  induction t with
  | nil => exact Int.ModEq.refl _
  | cons h t ih => exact (stable_value t e).add (e.mul ih)

theorem stable_rest (c : ℤ) (t : Tape) : Stable (fun x => rest c x t) := by
  intro q x y e
  induction t with
  | nil => exact Int.ModEq.refl _
  | cons h t ih => exact ((e.add_left c).mul ih).add_left _

/-- The square of 1 + pz has linear coefficient 2z after one digit is removed. -/
def adjust (p g z : ℤ) := 2*g*z+p*(g*z^2)

variable {p g u : ℤ} {r : ℤ → ℤ}

theorem adjustable (unit : u*(2*g) ≡ 1 [ZMOD p]) :
    Near p (2*g) u (adjust p g) := by
  refine ⟨unit,0,fun x => g*x^2,?_,?_⟩
  · exact fun e => (e.pow 2).mul_left g
  · intro x;rw [adjust,zero_add]

def warp (p g u : ℤ) (r : ℤ → ℤ) (d : ℕ) (x : ℤ) : ℤ :=
  x + p*(x*solve u (adjust p g) (r x) d)

theorem coordinate (unit : u*(2*g) ≡ 1 [ZMOD p]) (s : Stable r) (d : ℕ) :
    Near p 1 1 (warp p g u r d) := by
  refine ⟨by simp [Int.ModEq],0,fun x => x*solve u (adjust p g) (r x) d,?_,?_⟩
  · intro q x y e
    exact e.mul ((adjustable unit).inv_stable d (s e))
  · intro x;simp [warp]

theorem warps (unit : u*(2*g) ≡ 1 [ZMOD p]) (r : ℤ → ℤ) (d : ℕ) (x : ℤ) :
    g*(warp p g u r d x)^2 ≡ (g+p*r x)*x^2 [ZMOD p^d] := by
  have h := (adjustable unit).solves (r x) d
  apply Int.ModEq.trans _ (((h.mul_left p).add_left g).mul_right (x^2))
  unfold Int.ModEq warp adjust
  ring_nf

end Window.Fold

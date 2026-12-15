import Swirl

/-! Classical Cartesian partials, including the axis. Each slice is the
product of an affine factor and a Gaussian. -/
noncomputable section
namespace RingLab
open Real
variable {a ν t C s x y : ℝ}

def dx (U : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z => U z y) x
def dy (U : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (U x) y
def lap (U : ℝ → ℝ → ℝ) (x y : ℝ) := dx (dx U) x y + dy (dy U) x y

private theorem along (C s y x : ℝ) :
    HasDerivAt (fun z => ω C s (z^2+y^2))
      (ω C s (x^2+y^2)*(-2*x/s)) x := by
  have d := (((((hasDerivAt_id' x).fun_pow 2).add_const (y^2)).fun_neg.div_const s).exp).const_mul (C/s^2)
  unfold ω
  convert d using 1 <;> first | rfl | ring

private theorem reverse (C s x y : ℝ) :
    HasDerivAt (fun z => ω C s (x^2+z^2))
      (ω C s (x^2+y^2)*(-2*y/s)) y := by
  simpa only [add_comm (x^2)] using along C s x y

theorem ux (C s x y : ℝ) :
    dx (u C s) x y = -y * (ω C s (x^2+y^2)*(-2*x/s)) :=
  ((along C s y x).const_mul (-y)).deriv

theorem uy (C s x y : ℝ) :
    dy (u C s) x y = -1 * ω C s (x^2+y^2) + -y * (ω C s (x^2+y^2)*(-2*y/s)) :=
  ((hasDerivAt_id' y).fun_neg.fun_mul (reverse C s x y)).deriv

theorem vx (C s x y : ℝ) :
    dx (v C s) x y = ω C s (x^2+y^2) + x * (ω C s (x^2+y^2)*(-2*x/s)) := by
  simpa only [one_mul,dx,v] using ((hasDerivAt_id' x).fun_mul (along C s y x)).deriv

theorem vy (C s x y : ℝ) :
    dy (v C s) x y = x * (ω C s (x^2+y^2)*(-2*y/s)) :=
  ((reverse C s x y).const_mul x).deriv

theorem pressure (C x y : ℝ) (hs : 0<s) :
    dx (p C s) x y = x*(ω C s (x^2+y^2))^2 ∧
    dy (p C s) x y = y*(ω C s (x^2+y^2))^2 := by
  unfold dx dy p
  rw [(((along C s y x).fun_pow 2).const_mul (-s/4)).deriv,
    (((reverse C s x y).fun_pow 2).const_mul (-s/4)).deriv]
  norm_num
  constructor <;> field_simp <;> ring

theorem laplace (C s x y : ℝ) :
    let w := ω C s (x^2+y^2)
    let z := (4*(x^2+y^2)/s^2-8/s)*w
    lap (u C s) x y = -y*z ∧ lap (v C s) x y = x*z := by
  let f := along C s y x
  let g := reverse C s x y
  have h := (hasDerivAt_id' x)
  have k := (hasDerivAt_id' y)
  have i := f.fun_mul ((h.const_mul (-2)).div_const s)
  have j := g.fun_mul ((k.const_mul (-2)).div_const s)
  rw [lap,lap]
  change deriv (fun z => dx (u C s) z y) x + deriv (fun z => dy (u C s) x z) y = _ ∧
    deriv (fun z => dx (v C s) z y) x + deriv (fun z => dy (v C s) x z) y = _
  simp only [ux,uy,vx,vy]
  rw [(i.const_mul (-y)).deriv,((g.const_mul (-1)).fun_add (k.fun_neg.fun_mul j)).deriv,
      (f.fun_add (h.fun_mul i)).deriv,(j.const_mul x).deriv]
  constructor <;> ring

theorem width' (a ν t : ℝ) : HasDerivAt (width a ν) (4*ν) t := by
  have h := ((hasDerivAt_id' t).const_mul (4*ν)).const_add a
  rw [mul_one] at h
  exact h

theorem timeFactor (C q : ℝ) (hs : 0 < width a ν t) :
    HasDerivAt (fun z => ω C (width a ν z) q)
      (ν * ((4*q/(width a ν t)^2 - 8/width a ν t) * ω C (width a ν t) q)) t := by
  have h := width' a ν t
  have f := ((hasDerivAt_const t C).fun_div (h.fun_pow 2) (by positivity)).fun_mul
    ((hasDerivAt_const t (-q)).fun_div h hs.ne').exp
  unfold ω
  convert f using 1 <;> first | rfl | (norm_num; field_simp; ring)

theorem navierStokes (C x y : ℝ) (hs : 0 < width a ν t) :
    let s := width a ν t
    let U := u C s
    let V := v C s
    dx U x y + dy V x y = 0 ∧
    deriv (fun z => u C (width a ν z) x y) t + U x y*dx U x y + V x y*dy U x y =
      -dx (p C s) x y + ν*lap U x y ∧
    deriv (fun z => v C (width a ν z) x y) t + U x y*dx V x y + V x y*dy V x y =
      -dy (p C s) x y + ν*lap V x y := by
  have h := timeFactor C (x^2+y^2) hs
  have e := (h.const_mul (-y)).deriv
  have d := (h.const_mul x).deriv
  dsimp only
  rw [ux,uy,vx,vy,(pressure C x y hs).1,(pressure C x y hs).2,
    (laplace C _ x y).1,(laplace C _ x y).2]
  unfold u v
  rw [e,d]
  constructor
  · ring
  constructor <;> ring

end RingLab

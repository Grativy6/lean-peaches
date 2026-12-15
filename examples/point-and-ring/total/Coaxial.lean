import Budget

/-! Finite sums of coaxial Gaussians. The radial coordinate q is the square
of the physical radius. Different positive initial widths may be combined
with arbitrary real coefficients. Pressure includes every cross term. -/
noncomputable section
namespace RingLab.Mixture
open Real Finset
variable {ι : Type*} [Fintype ι] (c a : ι → ℝ) (ν t : ℝ)

def g (q : ℝ) := ∑ i, ω (c i) (width (a i) ν t) q
def g₁ (q : ℝ) := ∑ i, -ω (c i) (width (a i) ν t) q / width (a i) ν t
def g₂ (q : ℝ) := ∑ i, ω (c i) (width (a i) ν t) q / (width (a i) ν t)^2

def pair (C B s r q : ℝ) := -(s*r/(2*(s+r))) * (ω C s q*ω B r q)
def head (q : ℝ) := ∑ i, ∑ j, pair (c i) (c j) (width (a i) ν t) (width (a j) ν t) q

def U (x y : ℝ) := -y * g c a ν t (x^2+y^2)
def V (x y : ℝ) := x * g c a ν t (x^2+y^2)
def P (x y : ℝ) := head c a ν t (x^2+y^2)

theorem first (C s q : ℝ) : HasDerivAt (ω C s) (-ω C s q / s) q := by
  have e := (((hasDerivAt_id' q).fun_neg.div_const s).exp).const_mul (C/s^2)
  convert e using 1 <;> first | rfl | (unfold ω;ring)

theorem radial_first (q : ℝ) : HasDerivAt (g c a ν t) (g₁ c a ν t q) q := by
  exact HasDerivAt.fun_sum (fun i _ => first (c i) (width (a i) ν t) q)

theorem radial_second (q : ℝ) : HasDerivAt (g₁ c a ν t) (g₂ c a ν t q) q := by
  apply HasDerivAt.fun_sum
  intro i _
  have e := (first (c i) (width (a i) ν t) q).fun_neg.div_const (width (a i) ν t)
  convert e using 1 <;> first | rfl | ring

theorem pair_prime {s r : ℝ} (C B q : ℝ) (hs : 0<s) (hr : 0<r) :
    HasDerivAt (pair C B s r) (ω C s q * ω B r q / 2) q := by
  have e := ((first C s q).fun_mul (first B r q)).const_mul (-(s*r/(2*(s+r))))
  convert e using 1 <;> first | rfl | (field_simp;ring)

theorem pressure_prime (q : ℝ) (hw : ∀ i, 0<width (a i) ν t) :
    HasDerivAt (head c a ν t) ((g c a ν t q)^2/2) q := by
  rw [sq,g,sum_mul_sum,sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro j _
  exact pair_prime (c i) (c j) q (hw i) (hw j)

theorem temporal (q : ℝ) (hw : ∀ i, 0<width (a i) ν t) :
    HasDerivAt (fun v => g c a ν v q)
      (ν*(8*g₁ c a ν t q + 4*q*g₂ c a ν t q)) t := by
  unfold g g₁ g₂
  rw [mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert timeFactor (c i) q (hw i) using 1 <;> first | rfl | ring

section
variable {c a ν t}
theorem lineX (f : ℝ → ℝ) {b x y : ℝ} (h : HasDerivAt f b (x^2+y^2)) :
    HasDerivAt (fun s => f (s^2+y^2)) (2*x*b) x := by
  convert h.comp x (((hasDerivAt_id' x).fun_pow 2).add_const (y^2)) using 1 <;>
    first | rfl | (norm_num;ring)

theorem lineY (f : ℝ → ℝ) {b x y : ℝ} (h : HasDerivAt f b (x^2+y^2)) :
    HasDerivAt (fun s => f (x^2+s^2)) (2*y*b) y := by
  convert h.comp y (((hasDerivAt_id' y).fun_pow 2).const_add (x^2)) using 1 <;>
    first | rfl | (norm_num;ring)
end

theorem first_x (x y : ℝ) :
    dx (U c a ν t) x y = -y * (2*x*g₁ c a ν t (x^2+y^2)) ∧
    dx (V c a ν t) x y = 1*g c a ν t (x^2+y^2) + x*(2*x*g₁ c a ν t (x^2+y^2)) := by
  have r := lineX _ (radial_first c a ν t (x^2+y^2))
  exact ⟨(r.const_mul (-y)).deriv, ((hasDerivAt_id' x).fun_mul r).deriv⟩

theorem first_y (x y : ℝ) :
    dy (U c a ν t) x y = -1*g c a ν t (x^2+y^2) + -y*(2*y*g₁ c a ν t (x^2+y^2)) ∧
    dy (V c a ν t) x y = x*(2*y*g₁ c a ν t (x^2+y^2)) := by
  have r := lineY _ (radial_first c a ν t (x^2+y^2))
  exact ⟨((hasDerivAt_id' y).fun_neg.fun_mul r).deriv,(r.const_mul x).deriv⟩

theorem laplacians (x y : ℝ) :
    let k := 8*g₁ c a ν t (x^2+y^2) + 4*(x^2+y^2)*g₂ c a ν t (x^2+y^2)
    lap (U c a ν t) x y = -y*k ∧ lap (V c a ν t) x y = x*k := by
  have fx := lineX _ (radial_first c a ν t (x^2+y^2))
  have fy := lineY _ (radial_first c a ν t (x^2+y^2))
  have xx := (hasDerivAt_id' x).const_mul 2
  have yy := (hasDerivAt_id' y).const_mul 2
  have rx := xx.fun_mul (lineX _ (radial_second c a ν t (x^2+y^2)))
  have ry := yy.fun_mul (lineY _ (radial_second c a ν t (x^2+y^2)))
  dsimp only
  simp only [lap,show ∀ f, dx (dx f) x y = deriv (fun z => dx f z y) x from fun _ => rfl,
    show ∀ f, dy (dy f) x y = deriv (fun z => dy f x z) y from fun _ => rfl,
    (first_x c a ν t _ _).1,(first_x c a ν t _ _).2,
    (first_y c a ν t _ _).1,(first_y c a ν t _ _).2]
  rw [(rx.const_mul (-y)).deriv, ((fy.const_mul (-1)).fun_add
    ((hasDerivAt_id' y).fun_neg.fun_mul ry)).deriv,
    ((fx.const_mul 1).fun_add ((hasDerivAt_id' x).fun_mul rx)).deriv,(ry.const_mul x).deriv]
  constructor <;> ring

/-- Exact Cartesian equations for every finite superposition. This
is a special family. The combined pressure is recomputed from scratch. -/
theorem equations (x y : ℝ) (ha : ∀ i, 0<a i) (hv : 0<ν) (ht : 0≤t) :
    let u := U c a ν t
    let v := V c a ν t
    let p := P c a ν t
    dx u x y + dy v x y = 0 ∧
    deriv (fun s => U c a ν s x y) t + u x y*dx u x y + v x y*dy u x y =
      -dx p x y + ν*lap u x y ∧
    deriv (fun s => V c a ν s x y) t + u x y*dx v x y + v x y*dy v x y =
      -dy p x y + ν*lap v x y := by
  have hw (i : ι) := positive (ha i) hv ht
  have temp := temporal c a ν t (x^2+y^2) hw
  have pr := pressure_prime c a ν t (x^2+y^2) hw
  have px : dx (P c a ν t) x y = _ := (lineX _ pr).deriv
  have py : dy (P c a ν t) x y = _ := (lineY _ pr).deriv
  obtain ⟨ux,vx⟩ := first_x c a ν t x y
  obtain ⟨uy,vy⟩ := first_y c a ν t x y
  dsimp only
  rw [ux,uy,vx,vy,px,py,(laplacians c a ν t x y).1,(laplacians c a ν t x y).2]
  unfold U V
  rw [(temp.const_mul (-y)).deriv,(temp.const_mul x).deriv]
  exact ⟨by ring, by ring, by ring⟩

end RingLab.Mixture

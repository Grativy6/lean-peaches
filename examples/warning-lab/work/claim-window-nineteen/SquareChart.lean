import CurveChange

namespace Window.Fold
open Window.Turn

/-- A quadratic polynomial perturbed by p times an arbitrary integer polynomial. -/
structure Curve where
  p : ℤ
  a : ℤ
  b : ℤ
  g : ℤ
  t : Tape
  u : ℤ
  invert : u*(2*g) ≡ 1 [ZMOD p]

namespace Curve

variable (f : Curve)

def read (x : ℤ) := f.a+f.b*x+f.g*x^2+f.p*value x f.t
def slope (x : ℤ) := f.b+2*f.g*x+f.p*slopeAt x f.t
def pivot (d : ℕ) := solve f.u f.slope 0 d
def base (d : ℕ) := f.read (f.pivot d)
def coord (d : ℕ) (x : ℤ) := warp f.p f.g f.u (fun z => rest (f.pivot d) z f.t) d x

theorem stable : Stable f.read := by
  intro q x y h
  exact (((h.mul_left f.b).add_left f.a).add ((h.pow 2).mul_left _)).add
    ((stable_value f.t h).mul_left _)

theorem slope_near : Near f.p (2*f.g) f.u f.slope :=
  ⟨f.invert,f.b,_,stable_slope f.t,fun _ => rfl⟩

theorem center (d : ℕ) : f.slope (f.pivot d) ≡ 0 [ZMOD f.p^d] :=
  f.slope_near.solves 0 d

theorem only_center (d : ℕ) (x : ℤ) :
    f.slope x ≡ 0 [ZMOD f.p^d] ↔ x ≡ f.pivot d [ZMOD f.p^d] := by
  rw [←f.slope_near.exact (x:=x) (y:=f.pivot d)]
  exact ⟨fun h => h.trans (f.center d).symm,fun h => h.trans (f.center d)⟩

theorem consistent {d j : ℕ} (le : d≤j) :
    f.pivot j ≡ f.pivot d [ZMOD f.p^d] :=
  (f.only_center d _).mp ((f.center j).of_dvd (pow_dvd_pow _ le))

theorem near (d : ℕ) : Near f.p 1 1 (f.coord d) :=
  coordinate f.invert (stable_rest _ _) _

theorem linear (c x : ℤ) : f.read (c+x) =
    f.read c+f.slope c*x+(f.g+f.p*rest c x f.t)*x^2 := by
  rw [read,expand,read,slope]
  ring

theorem square (d : ℕ) (x : ℤ) :
    f.read (f.pivot d+x) ≡ f.base d+f.g*(f.coord d x)^2 [ZMOD f.p^d] := by
  rw [linear]
  have drop := ((f.center d).mul_right x).add_left (f.base d)
  rw [zero_mul,add_zero] at drop
  exact drop.add (warps f.invert (fun z => rest (f.pivot d) z f.t) d x).symm

theorem isometry (d r : ℕ) (x y : ℤ) :
    f.coord d x ≡ f.coord d y [ZMOD f.p^r] ↔ x ≡ y [ZMOD f.p^r] :=
  (f.near d).exact r

theorem covers (d : ℕ) (y : ℤ) : ∃ x, f.coord d x ≡ y [ZMOD f.p^d] :=
  ⟨_,(f.near d).solves y d⟩

theorem image (d : ℕ) (w : ℤ) :
    (∃ x, f.read x ≡ w [ZMOD f.p^d]) ↔
    ∃ y, f.base d+f.g*y^2 ≡ w [ZMOD f.p^d] := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨_,(f.square d (x-f.pivot d)).symm.trans ?_⟩
    rwa [add_sub_cancel]
  · rintro ⟨y,h⟩
    obtain ⟨x,he⟩ := f.covers d y
    exact ⟨_,(f.square d x).trans ((((he.pow 2).mul_left _).add_left _).trans h)⟩

end Curve
end Window.Fold

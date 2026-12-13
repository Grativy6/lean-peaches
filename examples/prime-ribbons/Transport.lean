import SixOrders

/-! Compare ribbons by CHARTER's diagonal transport in the
two conjugation eigen-coordinates. The choice of axes for
the original GPPR plane is part of this local example. -/
noncomputable section
namespace PrimeRibbon
open Route

structure Frame where
  X : ℝ
  Y : ℝ
  hx : X ≠ 0
  hy : Y ≠ 0

def F3 : Frame := ⟨3,1,by norm_num,by norm_num⟩
def F7 : Frame := ⟨-4,2,by norm_num,by norm_num⟩
def F13 : Frame := ⟨-5,3,by norm_num,by norm_num⟩
def F19 : Frame := ⟨-7,3,by norm_num,by norm_num⟩

def shell (a b : ℤ) := a*a+a*b+b*b
def presents (a b n : ℤ) (f : Frame) :=
  shell a b=n ∧ f.X=2*(a:ℝ)+b ∧ f.Y=(b:ℝ) ∧ n*n ≤ ((2*a+b)*b)^2

theorem frames : presents 1 1 3 F3 ∧ presents (-3) 2 7 F7 ∧
    presents (-4) 3 13 F13 ∧ presents (-5) 3 19 F19 := by
  norm_num [presents, shell,F3,F7,F13,F19]

theorem empty17 (a b : ℤ) : shell a b ≠ 17 := by
  intro eq
  have h := congrArg (fun z : ℤ => (z : ZMod 3)) eq
  have test : ∀ u v : ZMod 3, u*u+u*v+v*v ≠ 17 := by decide +kernel
  exact test a b (by simpa [shell] using h)

def transport (f g : Frame) (p : Pt) : Pt := (g.X/f.X*p.1, g.Y/f.Y*p.2)
def jac (f g : Frame) := (g.X/f.X)*(g.Y/f.Y)

theorem nonzero (f g : Frame) : jac f g ≠ 0 :=
  mul_ne_zero (div_ne_zero g.hx f.hx) (div_ne_zero g.hy f.hy)

theorem through (f g h : Frame) (p : Pt) :
    transport g h (transport f g p) = transport f h p := by
  have := g.hx
  have hy := g.hy
  ext <;> simp only [transport] <;> field_simp

def change (f g : Frame) (x : Steps) : Steps :=
  (transport f g x.1,transport f g x.2.1,transport f g x.2.2)

theorem recorded_area (f g : Frame) (x : Steps) (r : Route) :
    discrepancy (change f g x) r = jac f g * discrepancy x r := by
  have d (p q : Pt) : det (transport f g p) (transport f g q)=jac f g*det p q := by
    simp [transport,jac,det]; ring
  rcases x with ⟨u,v,w⟩
  simp only [change,area_rule,d]
  cases r <;> simp only [score] <;> ring

theorem same_readings (f g : Frame) (x : Steps) (r s : Route) :
    discrepancy (change f g x) r=discrepancy (change f g x) s ↔
      discrepancy x r=discrepancy x s := by
  rw [recorded_area,recorded_area,mul_right_inj' (nonzero f g)]

theorem carried (f g : Frame) :
    Function.Injective (discrepancy (change f g (vogel golden))) := by
  intro r s eq
  exact six inside ((same_readings f g _ r s).mp eq)

theorem still_open (f g : Frame) :
    discrepancy (change f g (unit golden)) r253=discrepancy (change f g (unit golden)) r325 :=
  (same_readings f g _ _ _).mpr (collision golden).1

#print axioms PrimeRibbon.frames
#print axioms PrimeRibbon.empty17
#print axioms PrimeRibbon.through
#print axioms PrimeRibbon.carried
#print axioms PrimeRibbon.still_open
end PrimeRibbon

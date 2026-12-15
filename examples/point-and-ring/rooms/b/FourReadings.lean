import TwoTones
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace RingLab.AngularPower
open Real TwoTones
open scoped BigOperators

/-! One radius and instant. Four point evaluations at equal energies.
The scalar v is twice the sine-four coefficient. -/

def atFour (x : Signal) (i : Fin 4) :=
  value x (match i.val with
    | 0 => π/8
    | 1 => 3*π/8
    | 2 => -(3*π/8)
    | _ => -(π/8))

def readV (y : Fin 4 → ℝ) := (y 0-y 1+y 2-y 3)/2

def Allowed (e : ℝ) (x : Signal) (y : Fin 4 → ℝ) :=
  ∀ i, |y i-atFour x i| ≤ e

private theorem diff (x : Signal) (t : ℝ) :
    value x t-value x (-t) = (2*x.b+x.v)*sin (2*t)+x.v*sin (4*t) := by
  rw [frequencies,frequencies,mul_neg,mul_neg,sin_neg,cos_neg,sin_neg,cos_neg]
  ring

theorem exactV (x : Signal) : readV (atFour x)=x.v := by
  change (value x (π/8)-value x (3*π/8)+value x (-(3*π/8))-value x (-(π/8)))/2=x.v
  have a := diff x (π/8)
  have b := diff x (3*π/8)
  rw [show 4*(π/8)=π/2 by ring,sin_pi_div_two] at a
  rw [show 4*(3*π/8)=π/2+π by ring,sin_add_pi,sin_pi_div_two,
      show 2*(3*π/8)=π-2*(π/8) by ring,sin_pi_sub] at b
  linarith

theorem deviation {e : ℝ} {x : Signal} {y : Fin 4 → ℝ} (ok : Allowed e x y) :
    |readV y-x.v| ≤ 2*e := by
  rw [←exactV x,readV,readV,abs_le]
  have a := abs_le.mp (ok 0)
  have b := abs_le.mp (ok 1)
  have c := abs_le.mp (ok 2)
  have d := abs_le.mp (ok 3)
  constructor <;> linarith

def tone (v : ℝ) : Signal := ⟨0,0,-v/2,0,v⟩

theorem tone_eval (v t : ℝ) : value (tone v) t=v/2*sin (4*t) := by
  rw [frequencies]
  dsimp only [tone]
  ring

theorem zero_reading {v e : ℝ} (small : |v|≤2*e) : Allowed e (tone v) (fun _ => 0) := by
  intro i
  rw [atFour,zero_sub,abs_neg,tone_eval,abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact le_trans (mul_le_of_le_one_right (by exact div_nonneg (abs_nonneg _) (by norm_num))
    (abs_sin_le_one _)) (by linarith)

/-- This radius is attained by the alternating readout. No estimator
on these four noisy observations can have a smaller worst-case radius. -/
theorem possible_radius {e R : ℝ} (he : 0≤e) :
    (∃ f : (Fin 4 → ℝ) → ℝ, ∀ x y, Allowed e x y → |f y-x.v| ≤ R) ↔ 2*e≤R := by
  constructor
  · rintro ⟨f,good⟩
    have a := abs_le.mp (good (tone (2*e)) _ (zero_reading (by rw [abs_of_nonneg (by linarith)])))
    have b := abs_le.mp (good (tone (-(2*e))) _
      (zero_reading (by rw [abs_neg,abs_of_nonneg (by linarith)])))
    dsimp only [tone] at a b
    linarith
  · exact fun h => ⟨readV,fun _ _ ok => (deviation ok).trans h⟩

def CommonSign (e V : ℝ) :=
  ∃ a b : Signal, V≤a.v ∧ b.v≤ -V ∧ ∃ y, Allowed e a y ∧ Allowed e b y

theorem separate {V e : ℝ} (pos : 0<V) : ¬CommonSign e V ↔ 2*e<V := by
  constructor
  · intro no
    by_contra! h
    apply no
    exact ⟨tone V,tone (-V),le_rfl,le_rfl,_,zero_reading (by rwa [abs_of_pos pos]),
      zero_reading (by rwa [abs_neg,abs_of_pos pos])⟩
  · rintro h ⟨a,b,u,v,y,p,q⟩
    have := abs_le.mp (deviation p)
    have := abs_le.mp (deviation q)
    linarith

theorem budget {V h B : ℝ} (pos : 0<V) (noise : 0<h) (fuel : 0<B) :
    ¬CommonSign (h/√(B/4)) V ↔ 16*h^2 < B*V^2 := by
  have part : 0<B/4 := by linarith
  have root := Real.sqrt_pos.mpr part
  rw [separate pos,←mul_div_assoc,div_lt_iff₀ root,
    ←sq_lt_sq₀ (by linarith : 0≤2*h) (mul_pos pos root).le,
    mul_pow,mul_pow,Real.sq_sqrt part.le]
  constructor <;> intro e <;> linarith

#print axioms exactV
#print axioms possible_radius
#print axioms budget

end RingLab.AngularPower

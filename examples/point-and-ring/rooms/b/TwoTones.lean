import CleanPeaches.Translation.Permits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RingLab.TwoTones

open Real CleanPeaches.Layer CleanPeaches.CorpusReceipt

/-! Signed readings at one radius and time. This coefficient model
contains a free constant and precisely orders 2 and 4. -/
structure Signal where
  c : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ

def value (x : Signal) (t : ℝ) :=
  x.c + x.a*cos (2*t) + x.b*sin (2*t) + sin (3*t)*(x.u*sin t + x.v*cos t)

theorem frequencies (x : Signal) (t : ℝ) :
    value x t = x.c + (x.a+x.u/2)*cos (2*t) + (x.b+x.v/2)*sin (2*t)
      - x.u/2*cos (4*t) + x.v/2*sin (4*t) := by
  have a := cos_sub_cos (4*t) (2*t)
  have b := sin_add_sin (4*t) (2*t)
  rw [show (4*t+2*t)/2=3*t by ring, show (4*t-2*t)/2=t by ring] at a b
  rw [value, sub_eq_iff_eq_add.mp a,show sin (4*t)=2*sin (3*t)*cos t-sin (2*t) by linarith]
  ring

theorem spans (c p q r s : ℝ) :
    ∃ x : Signal, ∀ t, value x t =
      c+p*cos (2*t)+q*sin (2*t)+r*cos (4*t)+s*sin (4*t) := by
  refine ⟨⟨c,p+r,q-s,-2*r,2*s⟩,fun t => ?_⟩
  rw [frequencies]
  dsimp only
  ring

def flat (c : ℝ) : Signal := ⟨c,0,0,0,0⟩
def hidden (c g : ℝ) : Signal := ⟨c,0,0,cos g,-sin g⟩

theorem hidden_value (c g t : ℝ) :
    value (hidden c g) t = c + sin (3*t)*sin (t-g) := by
  unfold value hidden
  rw [sin_sub]
  ring

theorem is_ripple (c g : ℝ) : ∃ t, value (hidden c g) t ≠ c := by
  by_contra! h
  have y := h (π/2)
  rw [hidden_value,show 3*(π/2)=π/2+π by ring,sin_add_pi,sin_pi_div_two,
      sin_sub,sin_pi_div_two,cos_pi_div_two] at y
  have cy : cos g=0 := by linarith
  have x := h (π/6)
  rw [hidden_value,show 3*(π/6)=π/2 by ring,sin_pi_div_two,sin_sub,cy,
      cos_pi_div_six] at x
  have pos : 0<√3 := Real.sqrt_pos.mpr (by norm_num)
  have sg := (mul_eq_zero.mp (show √3*sin g=0 by linarith)).resolve_left pos.ne'
  have trig := cos_sq_add_sin_sq g
  rw [cy,sg] at trig
  norm_num at trig

def grid (x : Signal) (j : Fin 6) := value x (j.val*π/3)
def seven (g : ℝ) (x : Signal) := (grid x,value x g)
def uniform (x : Signal) := ∀ t, value x t=value x 0

theorem same_seven (c g : ℝ) : seven g (flat c)=seven g (hidden c g) := by
  apply Prod.ext
  · funext j
    change value (flat c) _=value (hidden c g) _
    rw [hidden_value,show 3*(j.val*π/3)=(j.val:ℝ)*π by ring,sin_nat_mul_pi]
    simp [value,flat]
  · change value (flat c) g=value (hidden c g) g
    rw [hidden_value]
    simp [value,flat]

theorem open_question (c g : ℝ) :
    OpenAt (seven g) (fun _ => ()) uniform (flat c) ∧
    ¬Decodes (seven g) uniform (fun _ => ()) := by
  refine that_does_not_follow (same_seven c g) rfl ?_ ?_
  · intro t
    simp [value,flat]
  · intro eq
    obtain ⟨t,ne⟩ := is_ripple c g
    apply ne
    rw [eq t]
    simp [hidden_value]

private theorem at_zero (x : Signal) : grid x 0=x.c+x.a := by
  simp [grid,value]

private theorem at_one (x : Signal) : grid x 1=x.c-x.a/2+x.b*√3/2 := by
  have a : 2*(π/3)=π-π/3 := by ring
  change value x (((1:ℕ):ℝ)*π/3)=_
  rw [value,Nat.cast_one,one_mul,a,cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three,show 3*(π/3)=π by ring,sin_pi]
  ring

private theorem at_two (x : Signal) : grid x 2=x.c-x.a/2-x.b*√3/2 := by
  change value x (((2:ℕ):ℝ)*π/3)=_
  rw [value,Nat.cast_ofNat,show 2*(2*π/3)=π/3+π by ring,cos_add_pi,sin_add_pi,
    cos_pi_div_three,sin_pi_div_three,show 3*(2*π/3)=2*π by ring,sin_two_pi]
  ring

private theorem seen {x y : Signal} (same : grid x=grid y) :
    x.c=y.c ∧ x.a=y.a ∧ x.b=y.b := by
  have a := congrFun same 0
  have b := congrFun same 1
  have c := congrFun same 2
  rw [at_zero,at_zero] at a
  rw [at_one,at_one] at b
  rw [at_two,at_two] at c
  have pos : 0<√3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by linarith,by linarith,mul_right_cancel₀ pos.ne' (by linarith)⟩

private theorem constrain {x y : Signal} {t : ℝ} (same : grid x=grid y)
    (read : value x t=value y t) (live : sin (3*t)≠0) :
    (x.u-y.u)*sin t + (x.v-y.v)*cos t=0 := by
  obtain ⟨a,b,c⟩ := seen same
  rw [value,value,a,b,c,add_right_inj,mul_right_inj' live] at read
  linarith

theorem repair (g : ℝ) (p : sin g≠0) (q : sin (3*g)≠0) (r : sin (6*g)≠0) :
    Decodes (seven g) id (fun x => value x (2*g)) := by
  apply (decodes_iff ..).mpr
  intro x y same extra
  obtain ⟨base,first⟩ := Prod.mk.inj same
  obtain ⟨a,b,c⟩ := seen base
  have A := constrain base first q
  have B := constrain base extra (by rw [show 3*(2*g)=6*g by ring];exact r)
  have det : sin (2*g)*cos g-cos (2*g)*sin g=sin g := by
    rw [←sin_sub,show 2*g-g=g by ring]
  have u : x.u=y.u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x.u-y.u)*sin g=0 from ?_)).resolve_right p
    conv_lhs => rhs;rw [←det]
    linear_combination cos g*B - cos (2*g)*A
  have v : x.v=y.v := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x.v-y.v)*sin g=0 from ?_)).resolve_right p
    conv_lhs => rhs;rw [←det]
    linear_combination sin (2*g)*A - sin g*B
  cases x
  cases y
  simp_all only [id_eq]

private theorem no_zero {t : ℝ} (irr : Irrational t) {n : ℕ} (hn : n≠0) :
    sin ((n:ℝ)*(π*t)) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
  apply (irr.natCast_mul hn).ne_int k
  apply mul_right_cancel₀ pi_ne_zero
  rw [hk]
  ring

theorem irrational_repair {t : ℝ} (irr : Irrational t) :
    Decodes (seven (π*t)) id (fun x => value x (2*(π*t))) := by
  apply repair
  · simpa using no_zero irr (show 1≠(0:ℕ) by decide)
  · simpa using no_zero irr (show 3≠(0:ℕ) by decide)
  · simpa using no_zero irr (show 6≠(0:ℕ) by decide)

def golden := π*(3-√5)

theorem golden_repair : Decodes (seven golden) id (fun x => value x (2*golden)) := by
  have irr : Irrational (3-√5) := by
    simpa using ((by decide : Nat.Prime 5).irrational_sqrt.intCast_sub 3)
  exact irrational_repair irr

#print axioms frequencies
#print axioms spans
#print axioms hidden_value
#print axioms open_question
#print axioms repair
#print axioms golden_repair

end RingLab.TwoTones

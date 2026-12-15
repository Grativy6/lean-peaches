import BrakePulse

/-! Use the unforced equations at the instantaneous coefficients and
supply the one missing time derivative as a tangential body force. -/
noncomputable section
namespace RingLab.Brake
open Real RingLab.Mixture

def pressure (t x y : ℝ) := P (coeff (amount t)) initial (1/2) t x y

private theorem extra (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (amount s-amount t)*core s q) (force t q) t := by
  have h := timeFactor (a:=1) (ν:=1/2) 1 q (positive (by norm_num) (by norm_num) ht)
  convert ((amount_rate t).sub_const (amount t)).fun_mul h using 1
  all_goals first | rfl | simp [force,core]

theorem forced {t : ℝ} (ht : 0≤t) (x y : ℝ) :
    dx (u t) x y + dy (v t) x y = 0 ∧
    deriv (fun s => u s x y) t + u t x y * dx (u t) x y + v t x y * dy (u t) x y =
      -dx (pressure t) x y + (1/2) * lap (u t) x y + y * force t (x^2+y^2) ∧
    deriv (fun s => v s x y) t + u t x y * dx (v t) x y + v t x y * dy (v t) x y =
      -dy (pressure t) x y + (1/2) * lap (v t) x y - x * force t (x^2+y^2) := by
  let X := U (coeff (amount t)) initial (1/2)
  let Y := V (coeff (amount t)) initial (1/2)
  have b := equations (coeff (amount t)) initial (1/2) t x y widths (by norm_num) ht
  have hx : u t = X t := by funext r s; simp only [u,X,U,spin,frozen]
  have hy : v t = Y t := by funext r s; simp only [v,Y,V,spin,frozen]
  have d := temporal (coeff (amount t)) initial (1/2) t (x^2+y^2)
    (fun i => positive (widths i) (by norm_num) ht)
  have add := extra (x^2+y^2) ht
  have tx : deriv (fun s => u s x y) t =
      deriv (fun s => X s x y) t + y*force t (x^2+y^2) := by
    have h : (fun s => u s x y) = fun s => X s x y + y*((amount s-amount t)*core s (x^2+y^2)) := by
      funext s;unfold u X U spin;rw [frozen];unfold state;ring
    rw [h,show (fun s => X s x y) = (fun s => -y*g (coeff (amount t)) initial (1/2) s (x^2+y^2)) from rfl]
    exact ((d.const_mul (-y)).fun_add (add.const_mul y)).deriv.trans
      (by rw [(d.const_mul (-y)).deriv])
  have ty : deriv (fun s => v s x y) t =
      deriv (fun s => Y s x y) t - x*force t (x^2+y^2) := by
    have h : (fun s => v s x y) = fun s => Y s x y - x*((amount s-amount t)*core s (x^2+y^2)) := by
      funext s;unfold v Y V spin;rw [frozen];unfold state;ring
    rw [h,show (fun s => Y s x y) = (fun s => x*g (coeff (amount t)) initial (1/2) s (x^2+y^2)) from rfl]
    exact ((d.const_mul x).fun_sub (add.const_mul x)).deriv.trans (by rw [(d.const_mul x).deriv])
  rw [tx,ty,hx,hy]
  refine ⟨b.1,?_,?_⟩
  · rw [add_right_comm _ (y*force _ _),add_right_comm _ (y*force _ _)]
    exact congrArg (fun a : ℝ => a+y*force t (x^2+y^2)) b.2.1
  · rw [sub_add_eq_add_sub,sub_add_eq_add_sub]
    exact congrArg (fun a : ℝ => a-x*force t (x^2+y^2)) b.2.2

#print axioms forced
end RingLab.Brake

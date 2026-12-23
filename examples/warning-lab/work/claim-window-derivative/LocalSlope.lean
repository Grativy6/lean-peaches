import Readout
import Mathlib.NumberTheory.Padics.Hensel
noncomputable section
namespace Window.Derivative
open Window.Settling Polynomial

def radius (j : ℕ) : ℝ := ((2:ℕ):ℝ)^(-(j:ℤ))

theorem pos (j : ℕ) : 0<radius j := by unfold radius;positivity

theorem smaller {i j : ℕ} : radius i < radius j ↔ j < i := by
  unfold radius
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)]
  omega

theorem mul (i j : ℕ) : radius (i+j)=radius i*radius j := by
  unfold radius
  rw [Nat.cast_add,neg_add,zpow_add₀ (by norm_num : ((2:ℕ):ℝ)≠0)]

theorem zero_view (z : D) (l : ℕ) : view l z=0 ↔ ‖z‖≤radius l := by
  rw [radius,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
    RingHom.mem_ker]

theorem same_view (x y : D) (l : ℕ) : view l x=view l y ↔ ‖x-y‖≤radius l := by
  rw [←zero_view,map_sub,sub_eq_zero]

-- Expansion around the root itself works for either direction.
theorem linear_near {P : D[X]} {x z : D} (root : P.eval z=0)
    (near : ‖x-z‖ < ‖P.derivative.eval z‖) :
    ‖P.eval x‖=‖x-z‖ * ‖P.derivative.eval z‖ := by
  obtain ⟨u,e⟩ := P.binomExpansion z (x-z)
  rw [add_sub_cancel,root,zero_add] at e
  have a : P.eval x=(x-z)*(P.derivative.eval z+u*(x-z)) := by rw [e];ring
  have b : ‖u*(x-z)‖ < ‖P.derivative.eval z‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt near
  rw [a,norm_mul,PadicInt.norm_add_eq_max_of_ne b.ne',max_eq_left b.le]

theorem trade {P : D[X]} {x z : D} {q h w : ℕ}
    (root : P.eval z=0) (fixed : ‖P.derivative.eval z‖=radius h)
    (small : h<q) (eq : view q x=view q z) (room : h≤w) :
    view w (P.eval x)=0 ↔ view (w-h) x=view (w-h) z := by
  have close := ((same_view x z q).mp eq).trans_lt (smaller.mpr small)
  rw [zero_view,linear_near root (by rwa [fixed]),fixed,same_view]
  have e : radius w=radius (w-h)*radius h := by rw [←mul,Nat.sub_add_cancel room]
  rw [e,mul_le_mul_iff_left₀ (pos h)]

end Window.Derivative

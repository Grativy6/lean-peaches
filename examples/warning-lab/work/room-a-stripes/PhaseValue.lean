import PhaseBounds

noncomputable section
namespace Stripes.Phase
open Real Finset Polynomial Window.Settling

def turn (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def goalValue (k : ℕ) (z : ℂ) := (k.factorial:ℂ)*wave z L
def excess (k : ℕ) (z : ℂ) := ‖fall (k+1) z * G k z‖ - ‖goalValue k z‖

theorem excess_cont (k : ℕ) : Continuous (excess k) := by
  have h : Continuous (fall (k+1)) := (falling (k+1)).continuous_aeval
  unfold excess goalValue wave
  have := continuous_G k
  fun_prop

theorem turn_add (a b : ℝ) : turn (a+b)=turn a*turn b := by
  rw [turn,turn,turn,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem turn_period (j : ℕ) : turn (2*π*j)=1 := by
  rw [turn,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_comm _ (j:ℂ),mul_assoc,Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem fall_polar (k : ℕ) (z : ℂ) : (‖fall k z‖:ℂ)*turn (angles k z) = fall k z := by
  induction k with
  | zero => simp [fall,falling,angles,turn]
  | succ k ih =>
    rw [angles,sum_range_succ,turn_add,fall_succ,norm_mul,Complex.ofReal_mul]
    change (‖z-k‖:ℂ)*‖fall k z‖*(turn (angles k z)*turn (z-k).arg) = _
    rw [mul_comm (turn (angles _ _)),mul_mul_mul_comm,ih]
    exact congrArg (fun w => w*fall k z) (Complex.norm_mul_exp_arg_mul_I (z-k))

theorem norm_wave (z : ℂ) (s : ℝ) : ‖wave z s‖=Real.exp (z.re*s) := by
  simp [wave,Complex.norm_exp]

theorem goal_norm (k : ℕ) (z : ℂ) : ‖goalValue k z‖=(k.factorial:ℝ)*Real.exp (z.re*L) := by
  rw [goalValue,norm_mul,Complex.norm_natCast,norm_wave]

theorem goal_polar (k : ℕ) (z : ℂ) :
    (‖goalValue k z‖:ℂ)*turn (L*z.im) = goalValue k z := by
  rw [goal_norm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_exp,
    turn,mul_assoc,←Complex.exp_add,goalValue,wave]
  congr 2
  apply Complex.ext <;> simp
  ring

theorem target_root {k j : ℕ} {z : ℂ} (same : excess k z=0) (angle : phase k z=2*π*j) :
    F k z=0 := by
  have eq : ‖fall (k+1) z * G k z‖=‖goalValue k z‖ := sub_eq_zero.mp same
  have e : angles (k+1) z+(G k z).arg = 2*π*j + L*z.im := sub_eq_iff_eq_add.mp angle
  have q : fall (k+1) z * G k z = goalValue k z := by
    calc
      _ = (‖fall (k+1) z*G k z‖:ℂ)*turn (angles (k+1) z+(G k z).arg) := by
        rw [norm_mul,Complex.ofReal_mul,turn_add,mul_mul_mul_comm,fall_polar]
        exact congrArg (fun w => fall (k+1) z*w) (Complex.norm_mul_exp_arg_mul_I (G k z)).symm
      _ = _ := by rw [eq,e,turn_add,turn_period,one_mul,goal_polar]
  rw [remainder_identity,goalValue] at q
  exact sub_eq_self.mp q

end Stripes.Phase

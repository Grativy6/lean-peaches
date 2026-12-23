import Extensions
import ObstructionData

namespace Window.Nineteen
open Window.Fold Window.FixedPair Window.PrimeBand Window.Turn Polynomial

def Q (x : ℤ) := value x obstruction
def input (x : ℤ) := scale*32 + 361*curve.read x

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem probes241 :
    ∀ t : Fin 241, 2*Q (input t.val) =
      19*curve.slope t.val*value (38*t.val-3:ℤ) witness := by decide +kernel

noncomputable def diff : Tape → ℤ[X]
  | [] => 0
  | _::t => ofTape t+X*diff t

theorem deriv_value (t : Tape) (x : ℤ) : (diff t).eval x=slopeAt x t := by
  induction t with
  | nil => simp [diff,slopeAt]
  | cons a t ih => rw [diff,eval_add,eval_tape,eval_mul,eval_X,ih,slopeAt]

theorem deriv_cost (t : Tape) : (diff t).natDegree≤t.length-2 := by
  induction t with
  | nil => simp [diff]
  | cons a t ih =>
    by_cases small : t.length≤1
    · cases t with
      | nil => simp [diff,ofTape]
      | cons b xs =>
        have h : xs=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at small;omega)
        subst xs
        simp [diff,ofTape]
    rw [diff,List.length_cons]
    apply (natDegree_add_le _ _).trans
    exact max_le ((tape_cost _).trans (by omega))
      (natDegree_mul_le.trans (by rw [natDegree_X];omega))

noncomputable def rate : ℤ[X] := C 4+C (2*13)*X+C 19*diff tape

theorem rate_value (x : ℤ) : rate.eval x = curve.slope x := by
  simp only [rate,eval_add,eval_C,eval_mul,eval_X,deriv_value,curve,Curve.slope]

theorem rate_cost : rate.natDegree≤15 := by
  have a : (diff tape).natDegree≤15 := (deriv_cost _).trans (by decide)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_C];omega) ((natDegree_C_mul_le _ _).trans (by simp))))
    ((natDegree_C_mul_le _ _).trans a))

theorem identity (x : ℤ) :
    2*Q (input x)=19*curve.slope x*value (38*x-3) witness := by
  let c := C (38:ℤ)*X-C 3
  let f := C 2*(ofTape obstruction).comp model - C 19*rate*(ofTape witness).comp c
  have a : (ofTape obstruction).natDegree≤15 := (tape_cost _).trans (by decide)
  have b : (ofTape witness).natDegree≤225 := (tape_cost _).trans (by decide)
  have l : c.natDegree≤1 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have deg : f.natDegree<241 := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt _ _)
    · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
        (Nat.mul_le_mul a model_size))) (by decide)
    · exact lt_of_le_of_lt (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans rate_cost)
        (natDegree_comp_le.trans (Nat.mul_le_mul b l))) (by decide)
  have z : f=0 := by
    apply samples_suffice deg
    intro i
    simp only [f,c,eval_sub,eval_comp,eval_mul,eval_C,eval_X,eval_tape,read_model,rate_value,
      sub_eq_zero]
    exact probes241 i
  have h := congrArg (eval x) z
  simpa only [f,c,eval_sub,eval_comp,eval_mul,eval_C,eval_X,eval_tape,read_model,
    rate_value,eval_zero,sub_eq_zero,Q,input] using h

end Window.Nineteen

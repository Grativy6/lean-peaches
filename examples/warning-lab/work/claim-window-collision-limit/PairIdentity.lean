import PairData
namespace Window.FixedPair
open Window.Turn Window.PrimeBand Polynomial

def deviation (a y : ℤ) := y^2-2^32*a
def top (a y : ℤ) := atPair y (deviation a y) num
def bottom (a y : ℤ) := atPair y (deviation a y) den

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem excess_test :
    ∀ n : Fin 17, value (n.val:ℤ) excess =
      deviation (value n.val count16) (value n.val fit16) := by decide +kernel

theorem table_test :
    ∀ n : Fin 44, (n.val:ℤ)*atPair (value n.val fit16) (value n.val excess) den =
      atPair (value n.val fit16) (value n.val excess) num := by decide +kernel

theorem degree_eight : (ofTape fit16).natDegree≤8 :=
  (tape_cost _).trans (by decide)
theorem degree_seven : (ofTape excess).natDegree≤7 :=
  (tape_cost _).trans (by decide)

theorem excess_correct (x : ℤ) : value x excess=deviation (value x count16) (value x fit16) := by
  let f := ofTape excess - ((ofTape fit16)^2 - C (2^32)*ofTape count16)
  have deg : f.natDegree < 17 := by
    have a := (tape_cost count16).trans (by decide : count16.length-1≤16)
    have h := natDegree_pow_le (p:=ofTape fit16) (n:=2)
    apply lt_of_le_of_lt (natDegree_sub_le _ _) _
    apply max_lt (by have := degree_seven;omega)
    apply lt_of_le_of_lt (natDegree_sub_le _ _) _
    exact max_lt (by have := degree_eight;omega)
      (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega))
  have z : f=0 := by
    apply samples_suffice deg
    intro t
    simp only [f,eval_sub,eval_pow,eval_mul,eval_C,eval_tape,excess_test t,deviation,sub_self]
  have u := congrArg (eval x) z
  unfold f at u
  simpa only [eval_sub,eval_pow,eval_mul,eval_C,eval_tape,eval_zero,sub_eq_zero,deviation] using u

theorem universal (x : ℤ) :
    x * bottom (value x count16) (value x fit16) =
    top (value x count16) (value x fit16) := by
  let f := ofTape fit16
  let r := ofTape excess
  let g := X*substitute f r den - substitute f r num
  have low := degree_sub degree_eight degree_seven (by decide +kernel : budget 42 den=true)
  have high := degree_sub degree_eight degree_seven (by decide +kernel : budget 43 num=true)
  have h : g.natDegree < 44 := by
    unfold g f r
    apply lt_of_le_of_lt (natDegree_sub_le _ _) _
    apply max_lt _ (by omega)
    apply lt_of_le_of_lt natDegree_mul_le _
    rw [natDegree_X]
    omega
  have eq : g=0 := by
    apply samples_suffice h
    intro t
    simp only [g,f,r,eval_sub,eval_mul,eval_X,eval_substitute,eval_tape,table_test t,sub_self]
  have a := congrArg (eval x) eq
  rw [top,bottom,←excess_correct]
  simpa only [g,f,r,eval_sub,eval_mul,eval_X,eval_substitute,eval_tape,eval_zero,sub_eq_zero] using a

theorem row_identity (n : ℕ) :
    shift 16 n*bottom (atRow count16 n) (atRow fit16 n) =
    top (atRow count16 n) (atRow fit16 n) := universal _

end Window.FixedPair

import Lengths
namespace Window.Witness

theorem at_scale (R t : ℕ) :
    squareCost (R*t^2) R = R*(t+1)^2 := by
  rw [squareCost,show 4*(R*t^2)*R=(2*R*t)^2 by ring,Nat.sqrt_eq']
  ring

-- Produce equality at arbitrarily large input lengths, for each k and
-- each e>0. This concerns the price test, not existence of a hit.
theorem equality_family {k e z : ℕ} (he : 0<e) (hz : 0<z) :
    let t := 2*e*z-1
    let u := entry k*(k+1)*t^2 - (3+entry k*k)
    let a := 2*e*right k e*z^2
    squareCost (left k e u) (right k e) = 2*e*a ∧ minimum k e u = a+1 := by
  intro t u a
  have low : 1≤t := by
    have h := Nat.le_mul_of_pos_right (2*e) hz
    unfold t
    omega
  have le : 3+entry k*k ≤ entry k*(k+1)*t^2 := by
    have f := Nat.le_mul_of_pos_right (entry k*(k+1)) (show 0<t^2 by positivity)
    have g : 3≤entry k := by unfold entry Window.Roots.perStep;omega
    nlinarith only [f,g]
  have q : u+3+entry k*k=entry k*(k+1)*t^2 := by
    rw [Nat.add_assoc]
    exact Nat.sub_add_cancel le
  have bound : 1≤2*e*z := by change 0<2*e*z;positivity
  have eq : t+1=2*e*z := Nat.sub_add_cancel bound
  have b : left k e u=right k e*t^2 := by rw [left,right,q];ring
  have val : squareCost (left k e u) (right k e) = 2*e*a := by
    rw [b,at_scale,eq];unfold a;ring
  exact ⟨val,by rw [minimum,val,Nat.mul_div_cancel_left _ (by omega)]⟩

theorem straight : left 16 15 43105 = right 16 15 * 14^2 ∧
    squareCost (left 16 15 43105) (right 16 15)=2*15*424320 ∧
    minimum 16 15 43105=424321 := by decide +kernel

theorem exact_meeting :
    Real.sqrt (left 16 15 43105) + Real.sqrt (right 16 15) =
      Real.sqrt ((2*15*424320:ℕ):ℝ) := by
  have eq : 2*15*424320 = right 16 15 * 15^2 :=
    straight.2.1.symm.trans (by rw [straight.1,at_scale])
  rw [straight.1,eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  push_cast
  ring

theorem one_bit :
    (¬ ∃ v, Possible 16 15 43105 424320 v) ∧
    (∃ N, ∀ v≥N, Possible 16 15 43105 424321 v) := by
  rw [budget_iff _ _ _ _ (by decide) (by decide),pay_iff (by decide : 0<15),
      price_iff (by decide : 3≤16) (by decide : 2≤15),straight.2.2]
  decide

end Window.Witness

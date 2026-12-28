import FixedLamps
import OneWire

namespace Lamps

theorem ways_choose (d k : Nat) : ways d k = Nat.choose d k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [ways,mass,tag,wt,ite_eq_right (by omega),Nat.choose_zero_succ]
  | succ d ih =>
    cases k with
    | zero => rw [choose_zero,Nat.choose_zero_right]
    | succ k => rw [choose_succ,ih,ih,Nat.choose_succ_succ]

theorem rule (d q : Nat) : seats d q =
    run (q+1) (fun i => Nat.choose d (low d q+i)) := by
  simp only [price,ways_choose]

theorem first_price (d : Nat) : seats d 1 = BeforeOne.Desk.seats (d+1) := by
  rw [rule,BeforeOne.Desk.seats,ite_eq_right (by omega)]
  have H : low d 1 + 1 = d+1-(d+1)/2 := by unfold low;omega
  rw [← Nat.choose_symm (by omega : (d+1)/2≤d+1), ←H, Nat.choose_succ_succ]
  simp only [run,Nat.zero_add,Nat.add_zero]

theorem fixed_equiv (n d : Nat) :
    allows n d 1 ↔ BeforeOne.Desk.Fixed n (d+1) := by
  rw [capacity _ _ _ (by decide),first_price,BeforeOne.Desk.fixed_iff]

end Lamps

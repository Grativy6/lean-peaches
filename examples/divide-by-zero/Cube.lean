-- One statement, every subset of Lean's three standard axioms.
-- P = propext, C = Classical.choice, Q = Quot.sound.
-- These routes intentionally use more machinery than necessary.
namespace Cube

theorem bare : (17 : Nat) / 0 = 0 := rfl

theorem P : (17 : Nat) / 0 = 0 := by simp

theorem Q : (17 : Nat) / 0 = 0 := by
  have h : (fun b : Bool => (if b then 17 else 137 : Nat) / 0) = (fun _ => 0) := by
    funext b
    cases b <;> rfl
  exact congrFun h true

theorem C : (17 : Nat) / 0 = 0 := Classical.choice ⟨bare⟩

theorem PQ : (17 : Nat) / 0 = 0 := by
  have h : (fun n : Nat => n / 0) = (fun _ => 0) := funext Nat.div_zero
  exact congrFun h 17

theorem PC : (17 : Nat) / 0 = 0 := Classical.choice ⟨P⟩

theorem CQ : (17 : Nat) / 0 = 0 := Classical.choice ⟨Q⟩

theorem PCQ : (17 : Nat) / 0 = 0 := by omega

#print axioms bare
#print axioms P
#print axioms Q
#print axioms C
#print axioms PQ
#print axioms PC
#print axioms CQ
#print axioms PCQ

end Cube

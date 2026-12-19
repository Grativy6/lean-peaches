/- Reviewer #2 and the missing denominator
   Lean's Nat division returns 0 at divisor 0. This convention gives no
   license to cancel a zero factor or recover an ordinary probability.
   No imports, new axioms, or placeholders.
-/
namespace ReviewerTwo

theorem i_divided_by_zero : (17 : Nat) / 0 = 0 := rfl

-- The same destination, via a quotient, a witness, and an absurdly
-- expensive boarding pass. Every numerator flies in the same class.
theorem scenic_route : (17 : Nat) / 0 = 0 := by
  let R : Nat → Nat → Prop := fun _ _ => True
  let readout : Quot R → Nat :=
    Quot.lift (fun n : Nat => n / 0)
      (fun a b _ => (Nat.div_zero a).trans (Nat.div_zero b).symm)
  have pass : True = (0 / 0 = (0 : Nat)) :=
    propext ⟨fun _ => rfl, fun _ => True.intro⟩
  let pilot : {n : Nat // n / 0 = 0} :=
    Classical.choice ⟨⟨0, Eq.mp pass True.intro⟩⟩
  have sameSeat : Quot.mk R 17 = Quot.mk R pilot.val :=
    Quot.sound (r := R) True.intro
  exact (congrArg readout sameSeat).trans pilot.property

-- Proof irrelevance. Lean can equate any two proofs of a proposition.
theorem same_proof : i_divided_by_zero = scenic_route := rfl

-- The general rule can itself be proved with no axioms.
theorem any_two {P : Prop} (a b : P) : a = b := rfl

-- Trying to undo the division is where the elementary-school trick fails.
theorem no_refunds : ((17 : Nat) / 0) * 0 ≠ 17 := by decide

end ReviewerTwo

/- To inspect the dependencies with standard desktop Lean, uncomment the following lines.
#print axioms ReviewerTwo.i_divided_by_zero
#print axioms ReviewerTwo.scenic_route
#print axioms ReviewerTwo.same_proof
#print axioms ReviewerTwo.any_two
#print axioms ReviewerTwo.no_refunds
-/

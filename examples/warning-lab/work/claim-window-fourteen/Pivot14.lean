import Separator14
import Checks14

/- Split each finite test into two short lists of residues. The decision
   trees are ordinary functions. Their two specifications are proved
   on every input to which we apply them. -/
noncomputable section
namespace Fourteen
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

def leftSide (i : H) (a : Fin 9) (b : Fin 5) :=
  codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ

def rightSide (i : H) (c : Fin 7) (d : Fin 11) (e : Fin 13) :=
  codes i (a7 c).succ + codes i (a11 d).succ + codes i (a13 e).succ

def pivotValue (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) :=
  leftSide i a b + rightSide i c d e

theorem classify_left : ∀ (i : H) (a : Fin 9) (b : Fin 5),
    classify i (leftSide i a b % 4194304) =
    if i=3 ∧ a=2 ∧ b=4 then 1 else 2 := by decide +kernel

private def RightOK (i : H) := ∀ (c : Fin 7) (d : Fin 11) (e : Fin 13),
    classify i ((4194304 - rightSide i c d e % 4194304) % 4194304) =
    if i=3 ∧ c=1 ∧ d=7 ∧ e=3 then 1 else 0

private instance (i : H) : Decidable (RightOK i) := by unfold RightOK; infer_instance
private theorem right0 : RightOK 0 := by decide +kernel
private theorem right1 : RightOK 1 := by decide +kernel
private theorem right2 : RightOK 2 := by decide +kernel
private theorem right3 : RightOK 3 := by decide +kernel
private theorem right4 : RightOK 4 := by decide +kernel
private theorem right5 : RightOK 5 := by decide +kernel
private theorem right6 : RightOK 6 := by decide +kernel
private theorem right7 : RightOK 7 := by decide +kernel
private theorem right8 : RightOK 8 := by decide +kernel
private theorem right9 : RightOK 9 := by decide +kernel
private theorem right10 : RightOK 10 := by decide +kernel
private theorem right11 : RightOK 11 := by decide +kernel

theorem classify_right (i : H) : ∀ (c : Fin 7) (d : Fin 11) (e : Fin 13),
    classify i ((4194304 - rightSide i c d e % 4194304) % 4194304) =
    if i=3 ∧ c=1 ∧ d=7 ∧ e=3 then 1 else 0 := by
  change RightOK i
  have cases' : ∀ i : H, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by decide +kernel
  rcases cases' i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact right0
  · exact right1
  · exact right2
  · exact right3
  · exact right4
  · exact right5
  · exact right6
  · exact right7
  · exact right8
  · exact right9
  · exact right10
  · exact right11

theorem lost_at_twenty_two (i : H) (a : Fin 9) (b : Fin 5)
    (c : Fin 7) (d : Fin 11) (e : Fin 13) :
    pivotValue i a b c d e % 4194304 = 0 ↔
      i=3 ∧ a=2 ∧ b=4 ∧ c=1 ∧ d=7 ∧ e=3 := by
  constructor
  · intro z
    unfold pivotValue at z
    have eq : leftSide i a b % 4194304 =
        (4194304 - rightSide i c d e % 4194304) % 4194304 := by omega
    have both := congrArg (classify i) eq
    rw [classify_left,classify_right] at both
    split at both <;> split at both <;> first | contradiction | tauto
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide +kernel

theorem twenty_nine_branch :
    seed 3 % 8192 = 29 ∧ pivotValue 3 2 4 1 7 3 % 8388608 = 4194304 ∧
    29%9 = 2 ∧ 29%5 = 4 ∧ 29%7 = 1 ∧ 29%11 = 7 ∧ 29%13 = 3 ∧
    f (29:ℤ) = 42567525*2^39 := by decide +kernel

theorem all_pivots (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) :
    pivotValue i a b c d e % 8388608 ≠ 0 := by
  intro zero
  have z : pivotValue i a b c d e % 4194304 = 0 := by omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (lost_at_twenty_two i a b c d e).mp z
  rw [twenty_nine_branch.2.1] at zero
  contradiction

theorem pivot_width (k : ℕ) :
    (∀ i a b c d e, pivotValue i a b c d e % 2^k ≠ 0) ↔ 23 ≤ k := by
  constructor
  · intro h
    by_contra! low
    have z : pivotValue 3 2 4 1 7 3 % 4194304 = 0 :=
      (lost_at_twenty_two 3 2 4 1 7 3).mpr (by decide)
    exact h 3 2 4 1 7 3 (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (show k ≤ 22 by omega)) (Nat.dvd_of_mod_eq_zero z)))
  · intro ge i a b c d e bad
    exact all_pivots i a b c d e (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 ge) (Nat.dvd_of_mod_eq_zero bad)))

#print axioms lost_at_twenty_two
#print axioms twenty_nine_branch
#print axioms pivot_width
end Fourteen

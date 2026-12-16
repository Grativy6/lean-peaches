import CleanPeaches.Translation.Residue
import Mathlib.Tactic

/-! Two named copies of a value a and a third entry b. If the copies
are later withdrawn together, the third value is the answer. -/
namespace PrimeWorkshop.Common
open CleanPeaches.Residue

def named (a b : ℕ) : Record × Record × Record × Record :=
  (summarize [a,a,b], summarize [a,b], summarize [a,b], summarize [a,a])

private theorem duplicates (a b : ℕ) : summarize [a,a,b] = summarize [a,b] := by
  apply (all_moduli ..).mp
  simp [no_rows,correct]

private theorem two (a b : ℕ) : summarize [a,b] = some (make (gap a b) a) := by
  simp [summarize,merge,put,make]

theorem same_named (a b c d : ℕ) :
    named a b = named c d ↔ a=c ∧ gap a b=gap c d := by
  simp only [named,duplicates,two,Prod.mk.injEq, Option.some.injEq]
  constructor
  · rintro ⟨h,_,_,k⟩
    have e := congrArg Class.base k
    exact ⟨by simpa [make,gap] using e,congrArg Class.period h⟩
  · rintro ⟨rfl,h⟩
    simp [h]

theorem candidates (a b c : ℕ) :
    named a b = named a c ↔ c=a+gap a b ∨ c+gap a b=a := by
  rw [same_named]
  unfold gap
  omega

theorem one_bit {a b c d : ℕ} (eq : named a b = named c d)
    (side : b < a ↔ d < c) : b=d := by
  obtain ⟨ha,dist⟩ := (same_named ..).mp eq
  unfold gap at dist
  omega

theorem no_bit (a g : ℕ) (outside : a < g) {b : ℕ} (price : gap a b=g) :
    b=a+g := by
  unfold gap at price
  omega

theorem need_bit (a g : ℕ) (pos : 0<g) (inside : g≤a) :
    named a (a-g) = named a (a+g) ∧ summarize [a-g] ≠ summarize [a+g] := by
  constructor
  · rw [same_named]
    unfold gap
    omega
  · intro e
    have eq : make 0 (a-g) = make 0 (a+g) := Option.some.inj e
    have h := congrArg Class.base eq
    simp only [make, Nat.mod_zero] at h
    omega

theorem copy_witness : named 5 2 = named 5 8 ∧
    forces (summarize [2]) 5 2 ∧ forces (summarize [8]) 5 3 := by
  rw [correct,correct]
  decide +kernel

#print axioms same_named
#print axioms candidates
#print axioms one_bit
#print axioms no_bit
#print axioms need_bit
#print axioms copy_witness
end PrimeWorkshop.Common

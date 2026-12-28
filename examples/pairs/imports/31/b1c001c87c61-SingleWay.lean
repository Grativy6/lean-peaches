import FoldBack

namespace Fold
open Stripes.Reflection

/- Two synthetic boards. Every split balances. The first supports upward
   copies only. The other supports downward copies only. -/
def flipAt (b : Bool) (i : Nat) := if i=0 then b else !b
def parent (b : Bool) (i : Nat) := if flipAt b i then 2 else 1
def lower (b : Bool) (i : Nat) := if flipAt b i then 0 else 1
def upper (b : Bool) (i : Nat) := if flipAt b i then 3 else 1
def zero (_ : Nat) := 0
def upward (d : ℕ) (T L G : Word) := ∀ i, enters T L i →
  enters T L (i+2^d) ∧ G (i+2^d)=G i
def rising (a d : Nat) :=
  localOK (parent false) (lower false) (upper false) zero ∧
  upward d (parent false) (lower false) zero ∧ far a d (parent false) (lower false) zero ∧
  ¬reflects a d (parent false) (lower false) (upper false) zero
def falling (a d : Nat) :=
  localOK (parent true) (lower true) (upper true) zero ∧
  down d (parent true) (lower true) zero ∧
  ¬reflects a d (parent true) (lower true) (upper true) zero

theorem correct (b : Bool) : localOK (parent b) (lower b) (upper b) zero := by
  intro i
  cases h : flipAt b i <;> simp [parent,lower,upper,zero,h]

theorem never (b : Bool) (a d : Nat) :
    ¬reflects a d (parent b) (lower b) (upper b) zero := by
  intro e
  obtain ⟨j,h,p⟩ := arbitrarily_large a d 0 1
  have w := (e _ _ p).1
  cases b <;> simp [enters,parent,lower,flipAt,show j≠0 by omega] at w

theorem controls (a d : Nat) : rising a d ∧ falling a d := by
  refine ⟨⟨correct _,?_,?_,never _ a d⟩,correct _,?_,never _ a d⟩
  · intro i _
    simp [enters,parent,lower,flipAt,zero]
  · intro i _ b
    obtain ⟨j,h,q⟩ := arbitrarily_large a d i (b+1)
    refine ⟨j,by omega,q,?_,rfl⟩
    simp [enters,parent,lower,flipAt,show j≠0 by omega]
  · intro i h
    simp [enters,parent,lower,flipAt] at h

end Fold

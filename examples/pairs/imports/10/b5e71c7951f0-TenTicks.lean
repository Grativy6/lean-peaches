import OneLamp
namespace TenTicks
open OneLamp
def g := signal zeroLamp 2 3

theorem shortest (t : Nat) : recovers g 16 t ↔ 10 ≤ t := by
  have p : cycle g 16 := repeats zeroLamp 2 3 (by decide)
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro short
    have sample : ∀ i : Fin 9, g (11+i.val)=g (12+i.val) := by
      unfold g signal zeroLamp
      decide +kernel
    have bad : 11%16=12%16 := (h 11 12).mp (fun i w => sample ⟨i,by omega⟩)
    omega
  · intro long u v
    refine ⟨?_,fun h i _ => forward p h i⟩
    intro e
    have tab : ∀ a b : Fin 16, (∀ i : Fin 10, g (a.val+i.val)=g (b.val+i.val)) → a=b := by
      unfold g signal zeroLamp
      decide +kernel
    let a : Fin 16 := ⟨u%16,Nat.mod_lt _ (by decide)⟩
    let b : Fin 16 := ⟨v%16,Nat.mod_lt _ (by decide)⟩
    have left : same g a.val u := forward p (Nat.mod_mod _ _)
    have right : same g b.val v := forward p (Nat.mod_mod _ _)
    have eq : a=b := tab _ _ (fun i =>
      (left i.val).trans ((e i.val (by omega)).trans (right i.val).symm))
    exact congrArg Fin.val eq
end TenTicks

import ForcedPrime
import RowZeros
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Separable

noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.Warning Finset

-- Ordinary algebraic roots suffice for the degree comparison. They play
-- no part in locating the binary endings of the actual row numbers.
abbrev FieldOfRoots := AlgebraicClosure ℚ

theorem distinct_roots {F A B : ℤ[X]} {c : ℤ} (ne : c≠0)
    (cert : A*F + B*F.derivative = C c) :
    ∃ s : Finset FieldOfRoots, s.card=F.natDegree ∧ Zeros F s := by
  classical
  let m := Int.castRingHom FieldOfRoots
  let P := F.map m
  have cast : m c≠0 := by change (c:FieldOfRoots)≠0;exact_mod_cast ne
  have eq := congrArg (Polynomial.map m) cert
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,←derivative_map,map_C] at eq
  have sep : P.Separable := by
    refine ⟨C ((m c)⁻¹)*A.map m,C ((m c)⁻¹)*B.map m,?_⟩
    rw [mul_assoc,mul_assoc,←mul_add,show P=F.map m from rfl,eq,←map_mul,inv_mul_cancel₀ cast,map_one]
  refine ⟨P.roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots sep),
      ←(IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective (f:=m) Int.cast_injective _
  · intro z hz
    have nz : F≠0 := by
      intro h
      subst F
      rw [derivative_zero,mul_zero,mul_zero,add_zero] at cert
      exact ne (C_injective (cert.symm.trans (map_zero C).symm))
    have pnz := (Polynomial.map_ne_zero_iff (f:=m) Int.cast_injective).mpr nz
    have h := (mem_roots pnz).mp (Multiset.mem_toFinset.mp hz)
    rw [aeval_def,←eval_map]
    exact h

theorem earned_roots {k x : ℕ} (hk : 2≤k) (hit : Extra x k)
    (large : threshold k≤x.log2) :
    ∃ s : Finset FieldOfRoots, s.card=k ∧ Zeros (cleared k) s := by
  obtain ⟨_,_,_,ne,_,cert⟩ := derivative_cert hk (forced_prime (by omega) hit large)
  obtain ⟨s,size,z⟩ := distinct_roots ne cert
  exact ⟨s,size.trans (cleared_degree k).2,z⟩

end Window.Slots

import EEEOEEE
import CollatzMarks.Route

/-! Replay the exact initials through the existing inverse-route code.
Every high part q uses the same seven letters. -/
namespace Initials
open CollatzMarks

theorem actual : Route.walk ⟨9,1⟩ EEEOEEE.word = some ⟨384,40⟩ := by decide +kernel

theorem middle : Route.walk ⟨9,1⟩ "EEEO".toList = some ⟨48,5⟩ := by decide +kernel

theorem line (q : ℕ) : Meet (9*q+1) (384*q+40) := Route.walk_sound actual q

theorem exact_time (q : ℕ) :
    (collatzStep^[3]) (384*q+40) = 48*q+5 ∧
    (collatzStep^[7]) (384*q+40) = 2*(9*q+1) ∧
    (collatzStep^[8]) (384*q+40) = 9*q+1 ∧
    (shortcut^[7]) (384*q+40) = 9*q+1 := by
  have first : (collatzStep^[3]) (384*q+40) = 48*q+5 := by
    rw [show 384*q+40=2^3*(48*q+5) by ring,halve_pow]
  have eight : (collatzStep^[8]) (384*q+40) = 9*q+1 := by
    rw [show 8=4+(1+3) by decide,Function.iterate_add_apply,Function.iterate_add_apply,
      first, Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega),
      show 3*(48*q+5)+1=2^4*(9*q+1) by ring,halve_pow]
  have seven : (collatzStep^[7]) (384*q+40) = 2*(9*q+1) := by
    rw [show 7=3+(1+3) by decide,Function.iterate_add_apply,Function.iterate_add_apply,
      first,Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega),
      show 3*(48*q+5)+1=2^3*(2*(9*q+1)) by ring,halve_pow]
  refine ⟨first,seven,eight,?_⟩
  have a (v : ℕ) : shortcut (2*v)=v := by simp [shortcut]
  rw [show 384*q+40=2*(2*(2*(48*q+5))) by ring,
      Function.iterate_succ_apply,a,Function.iterate_succ_apply,a,
      Function.iterate_succ_apply,a,Function.iterate_succ_apply]
  have b : shortcut (48*q+5)=2*(2*(2*(9*q+1))) := by
    rw [shortcut,if_neg (by omega)];omega
  rw [b,Function.iterate_succ_apply,a,Function.iterate_succ_apply,a,Function.iterate_one,a]

#print axioms EEEOEEE.no_phantom_Es
#print axioms actual
#print axioms exact_time
end Initials

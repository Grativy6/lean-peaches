import Nineteen
import PaceTrial

/- Compare the small file to the actual observer, for all lengths.
   The mark is after n gaps, counting n+1 observed turns. -/
namespace ShortBridge
open Pace PaceTrial

theorem same_visible (t : Nat) : Nineteen.visible (t+1) ↔ visible t := by
  constructor
  · intro h r f g
    obtain ⟨p,u,b,l⟩ := g
    exact h ⟨r,by omega⟩ ⟨f,by omega⟩ p u (Nat.succ_lt_succ l)
  intro h r f p u v
  exact h _ _ ⟨p,u,Nat.le_of_lt_succ r.isLt,Nat.lt_of_succ_lt_succ v⟩

theorem same_first {n : Nat} (p : 0<n) (t : Nat) :
    Nineteen.first (n+1) (t+1) ↔ first n t := by
  constructor
  · rintro ⟨j,v,g⟩
    exact ⟨available.mpr (by omega),(same_visible t).mp v,
      fun i x z => Nat.le_of_succ_le_succ
        (g _ (Nat.succ_lt_succ (available.mp x).1) ((same_visible _).mpr z))⟩
  rintro ⟨h,v,g⟩
  have u := available.mp h
  refine ⟨by omega,(same_visible _).mpr v,?_⟩
  intro i q a
  cases i with
  | zero => omega
  | succ i => exact Nat.succ_le_succ (g i (available.mpr (by omega)) ((same_visible _).mp a))

theorem at_seventeen : first 16 18 :=
  (same_first (by decide : 0<16) 18).mp Nineteen.after_seventeen

theorem agreement {w : Pattern.Rates} {t : Nat} (h : Flow.Law w)
    (live : 0<w (t+1) (t+1)) :
    sensitive w t ↔ Nineteen.visible (t+1) :=
  (guard h live).trans (same_visible t).symm

end ShortBridge

#print axioms ShortBridge.same_visible
#print axioms ShortBridge.same_first
#print axioms ShortBridge.at_seventeen
#print axioms ShortBridge.agreement

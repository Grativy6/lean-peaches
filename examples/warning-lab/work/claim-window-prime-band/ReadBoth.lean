import LiftOne
import Sixteen

namespace Window.PrimeBand
open Window.Turn

instance (p x y : ℕ) : Decidable (Same p x y) := by unfold Same;infer_instance
instance (p x b : ℕ) : Decidable (Seen p b x) := by unfold Seen;infer_instance

variable {p u v q x y z b d : ℕ}

theorem Same.symm (h : Same p x y) : Same p y x := ⟨h.1.symm,h.2.symm⟩
theorem Same.join (h : Same p x y) (t : Same p y z) :
    Same p x z := ⟨h.1.trans t.1,h.2.trans t.2⟩
theorem Same.lower (h : Same p x y) (e : q∣p) : Same q x y :=
  ⟨h.1.of_dvd (by exact_mod_cast e),h.2.of_dvd (by exact_mod_cast e)⟩
theorem Seen.lower (h : Seen p b x) (e : q∣p) : Seen q b x :=
  ⟨h.1.of_dvd (by exact_mod_cast e),h.2.of_dvd (by exact_mod_cast e)⟩
theorem Seen.same (h : Seen p b x) (f : Seen p b y) :
    Same p x y := ⟨h.1.trans f.1.symm,h.2.trans f.2.symm⟩

theorem automatic (h : x ≡ y [MOD p]) : Same p x y :=
  ⟨row_agrees _ h,row_agrees _ h⟩

theorem trim (h : Same p x y) : Same p (x%p) (y%p) :=
  ((automatic (Nat.mod_modEq _ _)).join h).join (automatic (Nat.mod_modEq _ _).symm)

def turnOn (s : Tape) (p r : ℕ) :=
  (List.range p).any fun i => decide ((i:ℤ)*slope r s ≡ 1 [ZMOD (p:ℤ)])

def regular (p : ℕ) :=
  (List.range p).all fun r => turnOn count16 p r || turnOn fit16 p r

def exceptions (p : ℕ) :=
  (List.range p).flatMap fun x => ((List.range p).filter fun y =>
    decide (x<y ∧ Same p x y)).map fun y => (x,y)

theorem switch_on {s : Tape} (h : turnOn s p x=true) :
    Responsive s p x := by
  obtain ⟨i,_,w⟩ := List.any_eq_true.mp h
  exact ⟨i,of_decide_eq_true w⟩

theorem one_side (ok : regular p=true) (pos : 0<p) (x : ℕ) :
    Responsive count16 p x ∨ Responsive fit16 p x := by
  have h := List.all_eq_true.mp ok _ (List.mem_range.mpr (Nat.mod_lt x pos))
  rw [Bool.or_eq_true] at h
  rcases h with l|r
  · exact Or.inl ((switch_on l).move (Nat.mod_modEq _ _))
  · exact Or.inr ((switch_on r).move (Nat.mod_modEq _ _))

theorem within (ok : regular p=true) (pos : 0<p)
    (tie : x ≡ y [MOD p]) (read : Same (p^d) x y) : x ≡ y [MOD p^d] := by
  rcases one_side ok pos x with h|h
  · exact h.separates tie read.1
  · exact h.separates tie read.2

theorem listed (pos : 0<p) (low : x%p<y%p) (eq : Same p x y) :
    (x%p,y%p)∈exceptions p := by
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ pos),
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ pos),
      decide_eq_true ⟨low,trim eq⟩⟩,rfl⟩⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
theorem checks19 : regular 19=true ∧ exceptions 19=[] := by decide +kernel
theorem checks17 : regular 17=true ∧ exceptions 17=[(1,9)] := by decide +kernel

theorem exact19 (d x y : ℕ) :
    Same (19^d) x y ↔ x ≡ y [MOD 19^d] := by
  refine ⟨?_,automatic⟩
  intro h
  by_cases deep : d=0
  · simp [deep,Nat.ModEq,Nat.mod_one]
  have l := h.lower (dvd_pow_self 19 deep)
  apply within checks19.1 (by decide) _ h
  rcases lt_trichotomy (x%19) (y%19) with e|e|e
  · have u := listed (by decide) e l
    rw [checks19.2] at u
    contradiction
  · exact e
  · have u := listed (by decide) e l.symm
    rw [checks19.2] at u
    contradiction

end Window.PrimeBand

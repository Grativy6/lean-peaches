import CleanPeaches.Translation.Disclosure
import Mathlib.Tactic.Push

/-! Linkage is an input. If the only relation between two source states
is equality of their base reading, the earlier packet never shrinks the
current possibilities beyond that reading. -/
namespace CleanPeaches.Separate

open Disclosure

variable {X Y K G H : Type*}

/-- The earlier and current source may differ. Only the reading is shared. -/
abbrev Pair (f : X → Y) := {p : X × X // f p.1 = f p.2}

def observe (f : X → Y) (k : X → K) (p : Pair f) := (f p.val.2, k p.val.1)

theorem alternatives (f : X → Y) (k : X → K) (g : X → G) (h : X → H)
    (p : Pair f) (v : H) :
    (∃ q : Pair f, observe f k q = observe f k p ∧
      g q.val.2 = g p.val.2 ∧ h q.val.2 = v) ↔
    ∃ x, f x = f p.val.2 ∧ g x = g p.val.2 ∧ h x = v := by
  constructor
  · rintro ⟨q,eq,a,b⟩
    exact ⟨q.val.2,congrArg Prod.fst eq,a,b⟩
  · rintro ⟨x,e,a,b⟩
    exact ⟨⟨(p.val.1,x),p.property.trans e.symm⟩,Prod.ext e rfl,a,b⟩

theorem known_iff (f : X → Y) (k : X → K) (g : X → G) (h : X → H) (p : Pair f) :
    KnownAt (observe f k) (fun q => h q.val.2) (fun q => g q.val.2) p ↔
    KnownAt f h g p.val.2 := by
  constructor
  · intro known x fx gx
    exact known ⟨(p.val.1,x),p.property.trans fx.symm⟩ (Prod.ext fx rfl) gx
  · intro known q eq a
    exact known q.val.2 (congrArg Prod.fst eq) a

/-- A source that changes the sensitive value must disagree on the
retained packet if the identification needs the same-source link. -/
theorem witness {f : X → Y} {k : X → K} {g : X → G} {h : X → H} {x : X}
    (same : KnownAt (fun y => (f y,k y)) h g x) (gap : ¬KnownAt f h g x) :
    ∃ y, f y = f x ∧ g y = g x ∧ h y ≠ h x ∧ k y ≠ k x := by
  unfold KnownAt at gap
  push Not at gap
  obtain ⟨y,a,b,c⟩ := gap
  exact ⟨y,a,b,c,fun e => c (same y (Prod.ext a e) b)⟩

#print axioms alternatives
#print axioms known_iff
#print axioms witness
end CleanPeaches.Separate

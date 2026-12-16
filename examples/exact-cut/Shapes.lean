import Mail

/-! What a delivered address can settle. The finite checks below
quantify over all three names and every location of the prior loss. -/
namespace Mailing

def distinguishes (S : Pool) (x : Slot) :=
  ∀ u v, S u → S v → yes u x = yes v x → u.1 = v.1
def twoChecks (S : Pool) (x y : Slot) :=
  ∀ u v, S u → S v → yes u x = yes v x → yes u y = yes v y → u.1 = v.1

def flip (x : Slot) : Slot := (x.1,!x.2)
def next (i : Name) : Name := if i = 0 then 1 else if i = 1 then 2 else 0

theorem two_bits : ∀ x : Slot, ∀ u v : World, yes u x = yes v x →
    (if yes u x then
      yes u (next x.1,false) = yes v (next x.1,false) →
      yes u (next x.1,true) = yes v (next x.1,true) → u.1 = v.1
    else
      yes u (flip x) = yes v (flip x) →
      yes u (next x.1,false) = yes v (next x.1,false) → u.1 = v.1) := by
  decide +kernel

theorem one_bit : ∀ x y : Slot, x.1 ≠ y.1 → ∀ u v : World,
    yes u x = yes v x → yes u y = yes v y →
    yes u (if yes u x then flip y else flip x) =
      yes v (if yes u x then flip y else flip x) → u.1 = v.1 := by
  decide +kernel

theorem single_group {k : Mask} {x : Slot} (hx : k x = true) (w : World) :
    ∃ p q, twoChecks (child full k w) p q := by
  cases e : yes w x with
  | true =>
    refine ⟨(next x.1,false),(next x.1,true),?_⟩
    intro u v a b
    have eq := (a.2 x hx).trans (b.2 x hx).symm
    simpa only [(a.2 x hx).trans e,ite_true] using two_bits x u v eq
  | false =>
    refine ⟨flip x,(next x.1,false),?_⟩
    intro u v a b
    have eq := (a.2 x hx).trans (b.2 x hx).symm
    simpa only [(a.2 x hx).trans e,Bool.false_eq_true,ite_false] using two_bits x u v eq

theorem separate_groups {k : Mask} {x y : Slot} (hx : k x = true) (hy : k y = true)
    (diff : x.1 ≠ y.1) (w : World) :
    ∃ p, distinguishes (child full k w) p := by
  refine ⟨if yes w x then flip y else flip x,?_⟩
  intro u v a b
  have eq := (a.2 x hx).trans (b.2 x hx).symm
  have eq' := (a.2 y hy).trans (b.2 y hy).symm
  simpa only [a.2 x hx] using one_bit x y diff u v eq eq'

theorem different : ∀ u v : World, u.1 ≠ v.1 →
    ∃ p q : Bool, yes u (u.1,p) ≠ yes v (u.1,p) ∧
      yes u (v.1,q) ≠ yes v (v.1,q) := by decide +kernel

/-- For any two different pairs, their stored lists can differ
exactly at the two chosen addresses. -/
def hide (x y : Slot) : Mask := fun z => decide (z ≠ x ∧ z ≠ y)
def altered (x y : Slot) : World := (x.1,some (flip y))

theorem almost : ∀ x y : Slot, x.1 ≠ y.1 → ∀ z : Slot, hide x y z = true →
    yes (altered x y) z = yes (altered y x) z := by decide +kernel

theorem hidden (x y : Slot) (ne : x.1 ≠ y.1) :
    ¬solved (child full (hide x y) (altered x y)) := by
  intro yes'
  exact ne (yes' (altered x y) (altered y x) ⟨trivial,fun _ _ => rfl⟩
    ⟨trivial,fun z h => (almost x y ne z h).symm⟩)

end Mailing

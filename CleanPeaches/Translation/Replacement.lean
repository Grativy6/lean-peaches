module

public import CleanPeaches.Translation.Permits

/-!
Can a receiver retain every earlier positive result after forgetting
a distinction? An earlier test and the intended claim can differ.

Possible is the least visible extension of the old positives. Permits
is the greatest visible sound report of the target claim. There is room
for a replacement exactly when the first lies inside the second.
-/

@[expose] public section

namespace CleanPeaches.Layer

open CorpusReceipt

variable {X Y R : Type*}

/-- At least one state with this retained record passed the earlier test. -/
def Possible (f : X → Y) (r : X → R) (test : X → Prop) (x : X) : Prop :=
  ∃ y, f y = f x ∧ r y = r x ∧ test y

theorem possible_readable (f : X → Y) (r : X → R) (test : X → Prop) :
    Decodes f (Possible f r test) r := by
  apply (decodes_iff ..).2
  intro x y hf hr
  unfold Possible
  rw [hf, hr]

theorem least {f : X → Y} {r : X → R} (test : X → Prop) :
    Decodes f (Possible f r test) r ∧ (∀ x, test x → Possible f r test x) ∧
    ∀ report : X → Prop, Decodes f report r → (∀ x, test x → report x) →
      ∀ x, Possible f r test x → report x := by
  refine ⟨possible_readable .., fun x h => ⟨x, rfl, rfl, h⟩, ?_⟩
  rintro report visible keep x ⟨y, hf, hr, old⟩
  exact ((decodes_iff ..).mp visible y x hf hr).mp (keep y old)

/-- The same compatible pair can be read from either end. -/
theorem possible_iff_permits (f : X → Y) (r : X → R) (test P : X → Prop) :
    (∀ x, Possible f r test x → P x) ↔ (∀ x, test x → Permits f r P x) := by
  constructor
  · exact fun h x yes y hf hr => h y ⟨x, hf.symm, hr.symm, yes⟩
  · rintro h x ⟨y, hf, hr, yes⟩
    exact h y yes x hf.symm hr.symm

/-- Both inclusions are necessary. The first retains earlier positives.
The second prevents new positives from claiming more than the layer supports. -/
theorem replacement_bounds {f : X → Y} {r : X → R} {report : X → Prop}
    (visible : Decodes f report r) (test P : X → Prop) :
    ((∀ x, test x → report x) ∧ (∀ x, report x → P x)) ↔
      ((∀ x, Possible f r test x → report x) ∧ (∀ x, report x → Permits f r P x)) := by
  rw [do_not_claim_more_than_the_layer_permits P visible]
  exact and_congr_left' ⟨(least test).2.2 report visible,
    fun h x yes => h x ⟨x, rfl, rfl, yes⟩⟩

/-- Exact criterion for some visible replacement, even when the earlier
rule itself has no decoder at this layer. -/
theorem replacement_iff (f : X → Y) (r : X → R) (test P : X → Prop) :
    (∃ report : X → Prop, Decodes f report r ∧
        (∀ x, test x → report x) ∧ (∀ x, report x → P x)) ↔
      ∀ x, Possible f r test x → Permits f r P x := by
  constructor
  · rintro ⟨report, visible, both⟩
    obtain ⟨left,right⟩ := (replacement_bounds visible test P).mp both
    exact fun x yes => right x (left x yes)
  · intro h
    exact ⟨Possible f r test, possible_readable .., (least test).2.1, fun x yes => sound (h x yes)⟩

/-- Two compatible states suffice to disprove every proposed replacement.
A negative witness concerns the target claim, not just an inconclusive test. -/
theorem no_replacement_iff (f : X → Y) (r : X → R) (test P : X → Prop) :
    (¬ ∃ report : X → Prop, Decodes f report r ∧
        (∀ x, test x → report x) ∧ (∀ x, report x → P x)) ↔
      ∃ x y, f x = f y ∧ r x = r y ∧ test x ∧ ¬ P y := by
  classical
  rw [replacement_iff]
  constructor
  · intro bad
    by_contra h
    apply bad
    rintro z ⟨x, hx, rx, old⟩ y hy ry
    by_contra miss
    exact h ⟨x, y, hx.trans hy.symm, rx.trans ry.symm, old, miss⟩
  · rintro ⟨x, y, same, tag, old, miss⟩ h
    exact miss (h y ⟨x, same, tag, old⟩ y rfl rfl)

end CleanPeaches.Layer

module

public import CleanPeaches.Translation.Receipts

/-! “Do not claim more than the layer permits.”

A layer exposes a reading f and an optional receipt r. A state x is
used to name a reachable observation. An assertion is supported there
when it holds for every state that could have produced the observation.
Here "permits" concerns logical support. It supplies no authority to act.
-/

@[expose] public section

namespace CleanPeaches.Layer

open CorpusReceipt

variable {X Y R : Type*}

/-- The most that a sound positive report about P can assert at x. -/
def Permits (f : X → Y) (r : X → R) (P : X → Prop) (x : X) : Prop :=
  ∀ y, f y = f x → r y = r x → P y

/-- An open question has neither a supported yes nor a supported no. -/
def OpenAt (f : X → Y) (r : X → R) (P : X → Prop) (x : X) : Prop :=
  ¬Permits f r P x ∧ ¬Permits f r (fun y => ¬P y) x

theorem sound {f : X → Y} {r : X → R} {P : X → Prop} {x : X}
    (h : Permits f r P x) : P x := h x rfl rfl

/-- Support depends only on the evidence exposed by the layer. -/
theorem readable (f : X → Y) (r : X → R) (P : X → Prop) :
    Decodes f (Permits f r P) r := by
  apply (decodes_iff ..).2
  intro x y hf hr
  unfold Permits
  rw [hf, hr]

/-- A visible report is sound precisely when every positive assertion
stays inside the support of the layer. No obligation to answer at every
input and no assumption that an unreported claim is false are needed. -/
theorem do_not_claim_more_than_the_layer_permits
    {f : X → Y} {r : X → R} {report : X → Prop} (P : X → Prop)
    (visible : Decodes f report r) :
    (∀ x, report x → P x) ↔ ∀ x, report x → Permits f r P x := by
  constructor
  · intro valid x yes y hf hr
    apply valid
    rw [(decodes_iff ..).1 visible y x hf hr]
    exact yes
  · exact fun h x yes => sound (h x yes)

/-- This report attains the bound. It contains every sound report
readable from this same layer, including partial ones. -/
theorem greatest (f : X → Y) (r : X → R) (P : X → Prop) :
    Decodes f (Permits f r P) r ∧ (∀ x, Permits f r P x → P x) ∧
    ∀ report : X → Prop, Decodes f report r → (∀ x, report x → P x) →
      ∀ x, report x → Permits f r P x := by
  exact ⟨readable f r P, fun _ h => sound h, fun _ h =>
    (do_not_claim_more_than_the_layer_permits P h).mp⟩

/-- The original total answer is readable exactly when the bound
loses no true instances. -/
theorem exact_iff (f : X → Y) (r : X → R) (P : X → Prop) :
    Decodes f P r ↔ ∀ x, P x ↔ Permits f r P x := by
  constructor
  · intro h x
    exact ⟨(do_not_claim_more_than_the_layer_permits P h).mp (fun _ a => a) x,
      fun a => sound a⟩
  · intro h
    have eq : P = Permits f r P := funext fun x => propext (h x)
    exact eq.symm ▸ readable f r P

/-- A further summary can preserve or lose support. It cannot
create support for a stronger claim from unchanged evidence. -/
theorem forget {Z : Type*} (post : Y × R → Z) {f : X → Y} {r : X → R}
    {P : X → Prop} {x : X}
    (h : Permits (fun y => post (f y, r y)) (fun _ => ()) P x) :
    Permits f r P x := by
  intro y hf hr
  exact h y (congrArg post (Prod.ext hf hr)) rfl

theorem that_does_not_follow {f : X → Y} {r : X → R} {P : X → Prop} {x y : X}
    (same : f x = f y) (tag : r x = r y) (yes : P x) (no : ¬P y) :
    OpenAt f r P x ∧ ¬Decodes f P r := by
  refine ⟨⟨fun h => no (h y same.symm tag.symm),fun h => sound h yes⟩,?_⟩
  intro dec
  exact no (((decodes_iff ..).mp dec x y same tag).mp yes)

end CleanPeaches.Layer

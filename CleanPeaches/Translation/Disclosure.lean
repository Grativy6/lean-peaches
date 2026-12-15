module
public import CleanPeaches.Translation.Receipts

/-! What a recipient can infer once a requested answer is recoverable.
Only deterministic inference on the declared domain is in view. -/

@[expose] public section
namespace CleanPeaches.Disclosure

open CorpusReceipt
variable {X Y Z H R : Type*}

/-- At this state every compatible source agrees on h. -/
def KnownAt (f : X → Y) (h : X → H) (r : X → R) (x : X) : Prop :=
  ∀ y, f y = f x → r y = r x → h y = h x

/-- Can a working handoff introduce an extra distinction beyond the pair
of the old observation and the requested answer? -/
def Exact (f : X → Y) (g : X → Z) (r : X → R) : Prop :=
  ∀ x y, f x = f y → (r x = r y ↔ g x = g y)

theorem works {f : X → Y} {g : X → Z} {r : X → R} (e : Exact f g r) :
    Decodes f g r :=
  (decodes_iff ..).mpr fun x y hf => (e x y hf).mp

/-- If the old observation plus the correct answer already settles h,
so does every message which recovers that answer. -/
theorem forced {f : X → Y} {g : X → Z} {r : X → R}
    (d : Decodes f g r) {h : X → H} {x : X} (hx : KnownAt f h g x) :
    KnownAt f h r x :=
  fun y hf hr => hx y hf ((decodes_iff ..).mp d y x hf hr)

theorem same_knowledge {f : X → Y} {g : X → Z} {r : X → R}
    (e : Exact f g r) (h : X → H) (x : X) :
    KnownAt f h r x ↔ KnownAt f h g x := by
  refine ⟨?_,forced (works e)⟩
  intro k y hf hg
  exact k y hf ((e _ _ hf).mpr hg)

/-- An arbitrary working encoder can be replaced, on the same alphabet,
by one constant on states with the same observation and answer. The
constructor needs access to the original observation at encoding time. -/
theorem exact_of_decoder {f : X → Y} {g : X → Z} {r : X → R} (d : Decodes f g r) :
    ∃ s : X → R, Exact f g s := by
  let pair : X → Y × Z := fun x => (f x,g x)
  let point (x : X) : Set.range pair := ⟨pair x,x,rfl⟩
  let pick (v : Set.range pair) := v.property.choose
  have ok (x : X) : pair (pick (point x)) = pair x := (point x).property.choose_spec
  refine ⟨fun x => r (pick (point x)),?_⟩
  intro x y hf
  constructor
  · intro same
    have h1 : f (pick (point x)) = f x := congrArg Prod.fst (ok x)
    have h2 : f (pick (point y)) = f y := congrArg Prod.fst (ok y)
    have k := (decodes_iff ..).mp d _ _ (h1.trans (hf.trans h2.symm)) same
    exact (congrArg Prod.snd (ok x)).symm.trans (k.trans (congrArg Prod.snd (ok y)))
  · intro hg
    have e : point x = point y := Subtype.ext (Prod.ext hf hg)
    exact congrArg (fun v => r (pick v)) e

/-- The side information that is forced is exactly what f and g
determine. The hypothesis rules out a vacuous conclusion for an
alphabet too small to support any decoder. -/
theorem unavoidable {f : X → Y} {g : X → Z} (h : X → H) (x : X)
    (possible : ∃ s : X → R, Decodes f g s) :
    KnownAt f h g x ↔ ∀ r : X → R, Decodes f g r → KnownAt f h r x := by
  refine ⟨fun k _ d => forced d k,?_⟩
  intro all
  obtain ⟨_,d⟩ := possible
  obtain ⟨s,e⟩ := exact_of_decoder d
  exact (same_knowledge e h x).mp (all s (works e))

theorem exact_price [Fintype X] (f : X → Y) (g : X → Z) (b : ℕ) :
    (∃ r : X → Fin (2^b), Exact f g r) ↔ Nat.clog 2 (maxAnswers f g) ≤ b := by
  rw [← bits_iff]
  exact ⟨fun ⟨s,e⟩ => ⟨s,works e⟩,fun ⟨_,ok⟩ => exact_of_decoder ok⟩

end CleanPeaches.Disclosure

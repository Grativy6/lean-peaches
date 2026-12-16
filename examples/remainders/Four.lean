import Uncertain

/-! Two separate zeros and any number of ones. Exactly two suppliers gave the ones.
After at most one supplier leaves, the full desk still sees both values. -/
namespace PrimeWorkshop.Four
open CleanPeaches.Residue Loss Sources

abbrev Row (α : Type) := Bool ⊕ α
abbrev Label := Bool × Bool

variable {α : Type} [Fintype α] [DecidableEq α]

def name (f : α → Bool) : Row α → Label
  | .inl x => (false,x)
  | .inr x => (true,f x)

def readout : Row α → ℕ
  | .inl _ => 0
  | .inr _ => 1

def works (f : α → Bool) (t : Finset (Row α)) :=
  protects (name f) readout Finset.univ t 1

variable {t : Finset (Row α)} {f : α → Bool}

omit [Fintype α] [DecidableEq α] in
theorem value (f : α → Bool) (x : Row α) : readout x = (name f x).1.toNat := by
  cases x <;> rfl

omit [Fintype α] [DecidableEq α] in
theorem all_labels (h : Function.Surjective f) : Function.Surjective (name f) := by
  rintro ⟨b,i⟩
  obtain ⟨x,hx⟩ := h i
  cases b
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr x,by simp [name,hx]⟩

omit [DecidableEq α] in
/-- Lose the other supplier on the same side. The one we chose must still
have a representative in the selection, or parity would look settled. -/
theorem representative (ok : works f t) (i : Row α) : name f i ∈ t.image (name f) := by
  by_contra absent
  let b := (name f i).1
  let z := (name f i).2
  let gone : Finset Label := {(b,!z)}
  have answer := (equality ..).mp (ok gone (by simp [gone])) 2 (by decide) (!b).toNat
  rw [reading,reading] at answer
  have other : ∀ j ∈ live (name f) t gone, readout j % 2 = (!b).toNat := by
    intro j hj
    obtain ⟨inT,alive⟩ := Finset.mem_filter.mp hj
    have apart : name f j ≠ name f i :=
      fun eq => absent (Finset.mem_image.mpr ⟨j,inT,eq⟩)
    have neq : name f j ≠ (b,!z) := by simpa [gone] using alive
    rw [value f j]
    change name f j ≠ (b,z) at apart
    have otherBit : ∀ (l : Bool × Bool) (c w : Bool),
        l ≠ (c,w) → l ≠ (c,!w) → l.1.toNat % 2 = (!c).toNat := by decide +kernel
    exact otherBit _ b z apart neq
  have alive : i ∈ live (name f) Finset.univ gone := by
    simp [live,gone,b,z,Prod.ext_iff]
  have bad := answer.mp other i alive
  rw [value f i] at bad
  change b.toNat % 2 = (!b).toNat at bad
  exact (by decide : ∀ c : Bool, c.toNat % 2 ≠ (!c).toNat) b bad

omit [DecidableEq α] in
theorem exact_cover (surj : Function.Surjective f) :
    works f t ↔ ∀ l, l ∈ t.image (name f) := by
  constructor
  · intro ok l
    obtain ⟨i,rfl⟩ := all_labels surj l
    exact representative ok i
  intro cover gone _
  apply (equality ..).mpr
  intro m _ r
  rw [reading,reading]
  constructor
  · intro short i alive
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (cover (name f i))
    have a := (Finset.mem_filter.mp alive).2
    have e := short j (Finset.mem_filter.mpr ⟨hj,by rwa [eq]⟩)
    rwa [value f i,←eq,←value f j]
  · intro full i alive
    exact full i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp alive).2⟩)

/-- Four rows are necessary and sufficient for every known assignment
of the ones onto two nonempty groups. -/
theorem four (surj : Function.Surjective f) :
    (∃ t, works f t ∧ t.card = 4) ∧ ∀ t, works f t → 4 ≤ t.card := by
  have low (u : Finset (Row α)) (ok : works f u) : 4 ≤ u.card := by
    have all : (Finset.univ : Finset Label) ⊆ u.image (name f) :=
      fun l _ => (exact_cover surj).mp ok l
    have le := (Finset.card_le_card all).trans Finset.card_image_le
    simpa [Label] using le
  refine ⟨?_,low⟩
  let choose := Function.surjInv (all_labels surj)
  let u := Finset.univ.image choose
  have ok : works f u := by
    rw [exact_cover surj]
    intro l
    exact Finset.mem_image.mpr ⟨choose l,Finset.mem_image_of_mem _ (Finset.mem_univ l),
      Function.surjInv_eq (all_labels surj) l⟩
  have upper : u.card ≤ 4 := by
    simpa [Label] using (Finset.card_image_le (f:=choose) (s:=Finset.univ))
  exact ⟨u,ok,le_antisymm upper (low u ok)⟩

/-- With the partition unknown each row can be the sole representative of
a supplier. These cases all have the same four labels in play. -/
theorem every [Nontrivial α]
    (ok : ∀ f : α → Bool, Function.Surjective f → works f t) : t = Finset.univ := by
  have isolate (x : α) : works (fun i => decide (i=x)) t := by
    apply ok
    rintro (_|_)
    · obtain ⟨y,ne⟩ := exists_ne x
      exact ⟨y,by simp [ne]⟩
    exact ⟨x,by simp⟩
  apply Finset.eq_univ_of_forall
  intro i
  cases i with
  | inl b =>
    obtain ⟨x⟩ := (inferInstance : Nonempty α)
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (representative (isolate x) (.inl b))
    cases j with
    | inl y => simpa [show y=b by simpa [name] using eq] using hj
    | inr y => simp [name] at eq
  | inr x =>
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (representative (isolate x) (.inr x))
    cases j with
    | inl y => simp [name] at eq
    | inr y => simpa [show y=x by simpa [name] using eq] using hj

end PrimeWorkshop.Four

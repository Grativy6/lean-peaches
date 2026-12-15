import Mathlib.Data.Set.Basic

/-! Retargeting a menu of questions that each ask whether some
supplied atom is eligible. Every required group must be represented. -/
namespace RingLab.Retarget
open Set
variable {α : Type*} {must menu : Set (Set α)} {A B Q : Set α}

def hit (A Q : Set α) := ∃ x ∈ A, x ∈ Q

def valid (must : Set (Set α)) (A : Set α) := ∀ P ∈ must, hit A P

def agrees (menu : Set (Set α)) (A B : Set α) :=
  ∀ P ∈ menu, hit A P ↔ hit B P

def covered (menu : Set (Set α)) (Q : Set α) :=
  ∀ x ∈ Q, ∃ P ∈ menu, x ∈ P ∧ P ⊆ Q

theorem transfer (ok : covered menu Q) (eq : agrees menu A B) (h : hit A Q) :
    hit B Q := by
  obtain ⟨x, ha, hq⟩ := h
  obtain ⟨P, hp, hx, sub⟩ := ok x hq
  obtain ⟨y, hb, hy⟩ := (eq P hp).mp ⟨x,ha,hx⟩
  exact ⟨y,hb,sub hy⟩

theorem uncovered (miss : ¬ covered menu Q) :
    ∃ x ∈ Q, agrees menu Qᶜ (insert x Qᶜ) := by
  classical
  have bad : ∃ x ∈ Q, ¬ ∃ P ∈ menu, x ∈ P ∧ P ⊆ Q := by
    by_contra clean
    exact miss (fun x h => by
      by_contra nope
      exact clean ⟨x,h,nope⟩)
  obtain ⟨x,hx,no⟩ := bad
  refine ⟨x,hx,?_⟩
  intro P hp
  constructor
  · rintro ⟨y,hy,yp⟩
    exact ⟨y,Or.inr hy,yp⟩
  · rintro ⟨y,rfl | hy,yp⟩
    · by_contra none
      apply no
      refine ⟨P,hp,yp,?_⟩
      intro z hz
      by_contra absent
      exact none ⟨z,absent,hz⟩
    · exact ⟨y,hy,yp⟩

/-- The new question is forced by the domain, or it is a union of old tests. -/
theorem reusable :
    (∀ A B, valid must A → valid must B → agrees menu A B → (hit A Q ↔ hit B Q)) ↔
    (∃ P ∈ must, P ⊆ Q) ∨ covered menu Q := by
  classical
  constructor
  · intro all
    by_cases forced : ∃ P ∈ must, P ⊆ Q
    · exact Or.inl forced
    right
    by_contra miss
    obtain ⟨x,hx,eq⟩ := uncovered miss
    have first : valid must Qᶜ := by
      intro P hp
      by_contra none
      apply forced
      refine ⟨P,hp,?_⟩
      intro y hy
      by_contra bad
      exact none ⟨y,bad,hy⟩
    have second : valid must (insert x Qᶜ) := by
      intro P hp
      obtain ⟨y,hy,yp⟩ := first P hp
      exact ⟨y,Or.inr hy,yp⟩
    obtain ⟨y,hy,here⟩ := (all _ _ first second eq).mpr ⟨x,Or.inl rfl,hx⟩
    exact hy here
  · rintro (⟨P,hp,sub⟩ | cover) A B ha hb eq
    · obtain ⟨a,ma,pa⟩ := ha P hp
      obtain ⟨b,mb,pb⟩ := hb P hp
      exact iff_of_true ⟨a,ma,sub pa⟩ ⟨b,mb,sub pb⟩
    · exact ⟨transfer cover eq,transfer cover (fun T h => (eq T h).symm)⟩

/-- The largest input still compatible with a given old report. -/
def possible (menu : Set (Set α)) (A : Set α) :=
  {x | ∀ P ∈ menu, x ∈ P → hit A P}

def positives (must menu : Set (Set α)) (A : Set α) :=
  must ∪ {P | P ∈ menu ∧ hit A P}

theorem compatible :
    valid must B ∧ agrees menu A B ↔
    B ⊆ possible menu A ∧ valid (positives must menu A) B := by
  constructor
  · rintro ⟨ok,eq⟩
    constructor
    · intro x hx P hp xp
      exact (eq P hp).mpr ⟨x,hx,xp⟩
    · rintro P (hp | ⟨hp,yes⟩)
      · exact ok P hp
      · exact (eq P hp).mp yes
  · rintro ⟨sub,yes⟩
    refine ⟨fun P hp => yes P (Or.inl hp),?_⟩
    intro P hp
    constructor
    · exact fun h => yes P (Or.inr ⟨hp,h⟩)
    · rintro ⟨x,hx,xp⟩
      exact sub hx P hp xp

/-- Remove the new target from the largest compatible log and recheck
the known positive obligations. This decides whether a no is possible. -/
theorem can_miss :
    (∃ B, valid must B ∧ agrees menu A B ∧ ¬hit B Q) ↔
    valid (positives must menu A) (possible menu A \ Q) := by
  constructor
  · rintro ⟨B,ok,eq,no⟩ P hp
    obtain ⟨sub,yes⟩ := compatible.mp ⟨ok,eq⟩
    obtain ⟨x,hx,xp⟩ := yes P hp
    exact ⟨x,⟨sub hx,fun h => no ⟨x,hx,h⟩⟩,xp⟩
  · intro yes
    have h := (compatible (must:=must) (menu:=menu) (A:=A) (B:=possible menu A \ Q)).mpr
      ⟨fun _ hx => hx.1,yes⟩
    refine ⟨_,h.1,h.2,?_⟩
    rintro ⟨x,hx,xq⟩
    exact hx.2 xq

theorem can_hit (ok : valid must A) :
    (∃ B, valid must B ∧ agrees menu A B ∧ hit B Q) ↔
    hit (possible menu A) Q := by
  constructor
  · rintro ⟨B,h,e,x,hx,xq⟩
    exact ⟨x,(compatible.mp ⟨h,e⟩).1 hx,xq⟩
  · intro yes
    have base := (compatible (A:=A) (B:=A) (menu:=menu) (must:=must)).mp
      ⟨ok,fun _ _ => Iff.rfl⟩
    have on : valid (positives must menu A) (possible menu A) := by
      intro P hp
      obtain ⟨x,hx,xp⟩ := base.2 P hp
      exact ⟨x,base.1 hx,xp⟩
    have h := compatible.mpr ⟨Subset.refl _,on⟩
    exact ⟨_,h.1,h.2,yes⟩

#print axioms transfer
#print axioms uncovered
#print axioms reusable
#print axioms compatible
#print axioms can_miss
#print axioms can_hit
end RingLab.Retarget

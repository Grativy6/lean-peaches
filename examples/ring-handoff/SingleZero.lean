import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Card

/- An elementary form of the unique-representation sumset bound.
   If zero can be represented only as 0+0, adding B to A adds at
   least |B|-1 points. No condition on the order of the group. -/
namespace SingleZero
open Finset
open scoped Pointwise
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

def unique (A B : Finset G) :=
  ∀ a ∈ A, ∀ b ∈ B, a+b=0 → b=0

theorem growth (origin : 0 ∈ A) (u : unique A B) {b} (m : b ∈ B) (ne : b ≠ 0) :
    ∃ a ∈ A, a+b ∉ A := by
  by_contra! closed
  have sub : A.image (· + b) ⊆ A := by
    intro x h
    obtain ⟨y,t,rfl⟩ := mem_image.mp h
    exact closed y t
  have eq := eq_of_subset_of_card_le sub
    (card_image_of_injective A (add_left_injective b)).symm.le
  have hit : 0 ∈ A.image (· + b) := by rwa [eq]
  obtain ⟨a,h,p⟩ := mem_image.mp hit
  exact ne (u _ h _ m p)

def small (A B : Finset G) (a : G) := B.filter fun b => a+b ∈ A
def spill (A B : Finset G) (a : G) := (B \ small A B a).image (a + ·)
def large (A B : Finset G) (a : G) := A ∪ spill A B a

theorem conserve (A B : Finset G) (a : G) :
    (large A B a).card + (small A B a).card = A.card+B.card := by
  have sub : small A B a ⊆ B := filter_subset _ _
  have disj : Disjoint A (spill A B a) := by
    apply disjoint_left.mpr
    intro x m e
    obtain ⟨b,v,rfl⟩ := mem_image.mp e
    obtain ⟨t,g⟩ := mem_sdiff.mp v
    exact g (mem_filter.mpr ⟨t,m⟩)
  rw [large,card_union_of_disjoint disj,spill,
      card_image_of_injective _ (add_right_injective a),
      Nat.add_assoc,card_sdiff_add_card_eq_card sub]

theorem smaller (a b : G) (m : b∈B) (g : a+b∉A) :
    (small A B a).card < B.card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset (show small A B a ⊆ B from filter_subset _ _)).mpr
  exact ⟨b,m,fun old => g (mem_filter.mp old).2⟩

theorem inside (A B : Finset G) (a : G) :
    large A B a + small A B a ⊆ A+B := by
  intro z e
  obtain ⟨x,u,y,v,rfl⟩ := mem_add.mp e
  obtain ⟨m,g⟩ := mem_filter.mp v
  rcases mem_union.mp u with h|h
  · exact mem_add.mpr ⟨x,h,y,m,rfl⟩
  obtain ⟨b,l,rfl⟩ := mem_image.mp h
  exact mem_add.mpr ⟨a+y,g,b,(mem_sdiff.mp l).1,add_right_comm a y b⟩

theorem remains (u : unique A B) {a} (p : a∈A) :
    unique (large A B a) (small A B a) := by
  intro x q y r z
  obtain ⟨m,g⟩ := mem_filter.mp r
  rcases mem_union.mp q with h|h
  · exact u x h y m z
  obtain ⟨b,l,rfl⟩ := mem_image.mp h
  have zero := u _ g b (mem_sdiff.mp l).1 ((add_right_comm a y b).trans z)
  subst b
  rw [add_zero] at z
  exact u _ p y m z

theorem lower (origin : 0∈A) (start : 0∈B) (u : unique A B) :
    A.card+B.card ≤ (A+B).card+1 := by
  suffices ∀ n, ∀ U V : Finset G, V.card≤n → 0∈U → 0∈V → unique U V →
      U.card+V.card ≤ (U+V).card+1 from this B.card A B le_rfl origin start u
  intro n
  induction n with
  | zero =>
    intro U V b _ p _
    have g := card_pos.mpr (show V.Nonempty from ⟨_,p⟩)
    omega
  | succ n ih =>
    intro U V l x y g
    by_cases q : ∃ b ∈ V, b ≠ 0
    · obtain ⟨b,m,ne⟩ := q
      obtain ⟨a,p,r⟩ := growth x g m ne
      have t := smaller a b m r
      have k := ih (large U V a) (small U V a) (by omega)
        (mem_union_left _ x) (mem_filter.mpr ⟨y,by simpa⟩) (remains g p)
      rw [conserve] at k
      have := card_le_card (inside U V a)
      omega
    have sub : V ⊆ {0} := by
      intro b m
      exact mem_singleton.mpr (Classical.byContradiction (fun w => q ⟨b,m,w⟩))
    have h := card_le_card sub
    rw [card_singleton] at h
    have e : U ⊆ U+V := fun t p => mem_add.mpr ⟨t,p,0,y,add_zero _⟩
    exact Nat.add_le_add (card_le_card e) h

end SingleZero

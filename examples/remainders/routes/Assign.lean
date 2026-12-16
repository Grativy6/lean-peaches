import Choices

/-! Every supplier has one designated survivor. Its identity can be assigned
arbitrarily while keeping all the counts. -/
namespace PrimeWorkshop.Choices
open Finset Routes

variable {I : Type*} [DecidableEq I] [Fintype I]

def assign (f : I → I) : Plans I I := fun i =>
  insert univ ((univ.filter fun a => f a = i).image fun a => univ.erase a)

variable (f : I → I) (g : Finset I)

theorem assignment (i : I) : i ∈ live (assign f) univ g ↔
    g = ∅ ∨ ∃ a, f a = i ∧ ∀ b ∈ g, b = a := by
  have h : Disjoint univ g ↔ g = ∅ := by
    rw [Finset.disjoint_right,eq_empty_iff_forall_notMem]
    simp
  rw [live,mem_filter]
  simp [assign,h,avoids]

theorem trace : live (assign f) univ g =
    if g = ∅ then univ else (live spread univ g).image f := by
  ext i
  rw [assignment]
  by_cases e : g = ∅
  · simp [e]
  simp only [e,ite_false,false_or,mem_image,spread_live,mem_univ,true_and,and_comm]

theorem same_counts :
    (live (assign f) univ g).card = (live spread univ g).card := by
  rw [trace]
  by_cases e : g = ∅
  · simp [e,live,spread]
  simp only [e,ite_false]
  apply card_image_of_injOn
  intro i hi j hj _
  obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp e
  exact (((spread_live univ g i).mp hi).2 a ha).symm.trans
    (((spread_live univ g j).mp hj).2 a ha)

theorem bill (s : Finset I) {k : ℕ} (hk : 1 ≤ k) :
    enough (assign f) s k ↔ univ.image f ⊆ s := by
  constructor
  · intro h i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    have eq : live (assign f) univ {a} = {f a} := by
      simp [trace,(at_one a a).1]
    obtain ⟨j,hj⟩ := h {a} (by simpa using hk) (by simp [eq])
    have j0 : j ∈ live (assign f) univ {a} :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    rw [eq,mem_singleton] at j0
    exact j0 ▸ (mem_filter.mp hj).1
  · rintro h gone _ ⟨i,hi⟩
    by_cases e : gone = ∅
    · refine ⟨f i,mem_filter.mpr ⟨h (mem_image_of_mem f (mem_univ i)),?_⟩⟩
      simp [assign,e]
    have inImage := hi
    rw [trace] at inImage
    simp only [e,ite_false] at inImage
    have hs := h (image_subset_image (f:=f) (subset_univ _) inImage)
    exact ⟨i,mem_filter.mpr ⟨hs,(mem_filter.mp hi).2⟩⟩

/-- Any prescribed nonempty set of report IDs can be the unique minimum. -/
theorem prescribe (t : Finset I) (pos : t.Nonempty) :
    ∃ f : I → I, ∀ s : Finset I, ∀ k : ℕ, 1 ≤ k → (enough (assign f) s k ↔ t ⊆ s) := by
  obtain ⟨a,ha⟩ := pos
  let f := fun i => if i ∈ t then i else a
  have eq : univ.image f = t := by
    ext i
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      by_cases hj : j ∈ t <;> simp [f,hj,ha]
    · exact fun h => mem_image.mpr ⟨i,mem_univ _,by simp [f,h]⟩
  exact ⟨f,fun s k hk => by rw [bill f s hk,eq]⟩

#print axioms same_counts
#print axioms bill
#print axioms prescribe

end PrimeWorkshop.Choices

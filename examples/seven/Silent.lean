import Omissions

/-! Damage happens to the sorted source once, before the first question.
A surviving entry answers every repeat in the same way. The budget is
the number of original entries removed, including neither natural gap. -/
namespace Seven
open Finset BinarySlices.Ticket

def scattered (e : ℕ) (s r : Finset ℕ) := r ⊆ s ∧ (s \ r).card ≤ e

def stretch (e : ℕ) (s r : Finset ℕ) := scattered e s r ∧
  ∀ a b : ℕ, a ∈ s \ r → b ∈ s \ r → ∀ x ∈ s, a ≤ x → x ≤ b → x ∉ r

def band (m : ℕ) (i : Model) := Icc (left m i) (right m i)
def price (m : ℕ) (i : Model) := 4*m-2*left m i

theorem apart {m : ℕ} (hm : 2 ≤ m) {i j : Model} (diff : i ≠ j) :
    holes m i ⊆ row m j := by
  have hi := bounds hm i
  have hj := bounds hm j
  have ne := (distinct hm).ne diff
  intro x hx
  simp only [holes,mem_insert,mem_singleton] at hx
  rw [present]
  omega

theorem forced {s t r : Finset ℕ} (ht : r ⊆ t) :
    s \ t ⊆ s \ r := by
  intro x h
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun a => (mem_sdiff.mp h).2 (ht a)⟩

theorem loose {m e : ℕ} (hm : 2 ≤ m) {i j : Model} (diff : i ≠ j) :
    (∃ r, scattered e (row m i) r ∧ scattered e (row m j) r) ↔ 2 ≤ e := by
  have eq (a b : Model) (d : a ≠ b) : row m a \ row m b = holes m b := by
    ext x
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      by_contra h'
      exact hb (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h'⟩)
    intro h
    exact mem_sdiff.mpr ⟨apart hm d.symm h,fun h' => (mem_sdiff.mp h').2 h⟩
  constructor
  · rintro ⟨r,⟨_,p⟩,q,_⟩
    have sub := forced (s:=row m i) q
    rw [eq i j diff] at sub
    exact (size hm j) ▸ ((card_le_card sub).trans p)
  intro h
  have cost (a b : Model) (d : a ≠ b) :
      scattered e (row m a) (row m a ∩ row m b) := by
    refine ⟨inter_subset_left,?_⟩
    have z : row m a \ (row m a ∩ row m b) = row m a \ row m b := by
      ext; simp
    rw [z,eq a b d,size hm]
    exact h
  exact ⟨_,cost i j diff,inter_comm (row m j) (row m i) ▸ cost j i diff.symm⟩

theorem inside {m : ℕ} (hm : 2 ≤ m) {i j : Model} (le : left m i ≤ left m j) :
    holes m j ⊆ band m i := by
  have a := bounds hm i
  have b := bounds hm j
  intro x h
  simp only [holes,mem_insert,mem_singleton] at h
  rw [band,mem_Icc]
  omega

theorem length {m : ℕ} (hm : 2 ≤ m) {i j : Model} (le : left m i ≤ left m j) :
    (band m i \ holes m j).card = price m i := by
  rw [card_sdiff_of_subset (inside hm le),size hm,band,Nat.card_Icc,price]
  have h := bounds hm i
  omega

theorem no_pair {m e : ℕ} (hm : 2 ≤ m) {i j : Model} (lt : left m i < left m j)
    {r : Finset ℕ} (h : stretch e (row m j) r)
    (lo : left m i ∉ r) (hi : right m i ∉ r) : price m i ≤ e := by
  have d : i ≠ j := fun eq => lt.ne (congrArg _ eq)
  have sub : band m i \ holes m j ⊆ row m j \ r := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    obtain ⟨l,u⟩ := mem_Icc.mp a
    have inRow : x ∈ row m j := mem_sdiff.mpr
      ⟨mem_range.mpr (by have := bounds hm i; omega),b⟩
    exact mem_sdiff.mpr ⟨inRow,h.2 _ _
      (mem_sdiff.mpr ⟨apart hm d (by simp [holes]),lo⟩)
      (mem_sdiff.mpr ⟨apart hm d (by simp [holes]),hi⟩) x inRow l u⟩
  rw [← length hm lt.le]
  exact (card_le_card sub).trans h.1.2

theorem cut {m e : ℕ} (hm : 2 ≤ m) {i j : Model} (le : left m i ≤ left m j)
    (enough : price m i ≤ e) : stretch e (row m j) (full m \ band m i) := by
  have eq : row m j \ (full m \ band m i) = band m i \ holes m j := by
    ext x
    have sub : x ∈ band m i → x ∈ full m := fun h =>
      mem_range.mpr (by have := (mem_Icc.mp h).2; have := bounds hm i; omega)
    simp only [row,mem_sdiff]
    tauto
  refine ⟨⟨?_,by rw [eq,length hm le]; exact enough⟩,?_⟩
  · intro x h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨a,fun z => b (inside hm le z)⟩
  rw [eq]
  intro a b ha hb x _ l u hx
  exact (mem_sdiff.mp hx).2 (mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_sdiff.mp ha).1).1.trans l,u.trans (mem_Icc.mp (mem_sdiff.mp hb).1).2⟩)

theorem collision {m e : ℕ} (hm : 2 ≤ m) {i j : Model} (lt : left m i < left m j) :
    (∃ r, stretch e (row m i) r ∧ stretch e (row m j) r) ↔ price m i ≤ e := by
  constructor
  · rintro ⟨r,h,k⟩
    apply no_pair hm lt k <;> intro h' <;> have := present.mp (h.1.1 h') <;> tauto
  intro h
  exact ⟨_,cut hm (le_refl _) h,cut hm lt.le h⟩
end Seven

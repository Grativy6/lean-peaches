import StoredRank

namespace ExactCut
open Seven Finset BinarySlices.Ticket

def indexOf (a c x : ℕ) := if x < a then x else if x < c then x-1 else x-2

theorem index {m x : ℕ} (hm : 2 ≤ m) (i : Model) (hx : x ∈ row m i) :
    rank (row m i) x = indexOf (left m i) (right m i) x := by
  have hi := bounds hm i
  obtain ⟨size,na,nc⟩ := present.mp hx
  have grid : (row m i).filter (· < x) = range x \ holes m i := by
    ext y
    simp only [mem_filter,present,mem_sdiff,mem_range,holes,mem_insert,mem_singleton]
    omega
  rw [rank,grid,indexOf]
  split_ifs with a c
  · have e : range x \ holes m i = range x := by
      ext y
      simp only [mem_sdiff,mem_range,holes,mem_insert,mem_singleton]
      omega
    rw [e,card_range]
  · have e : range x \ holes m i = range x \ {left m i} := by
      ext y
      simp only [mem_sdiff,mem_range,holes,mem_insert,mem_singleton]
      omega
    have sub : ({left m i} : Finset ℕ) ⊆ range x := singleton_subset_iff.mpr (mem_range.mpr (by omega))
    rw [e,card_sdiff_of_subset sub,card_singleton,card_range]
  have sub : holes m i ⊆ range x := by
    intro y hy
    simp only [holes,mem_insert,mem_singleton] at hy
    rw [mem_range];omega
  rw [card_sdiff_of_subset sub,card_range,Seven.size hm]

def atCut (m : ℕ) (i : Model) (b d : ℕ) := keep (row m i) b d
def visible (m a c b d x : ℕ) :=
  x ≤ 4*m+1 ∧ x ≠ a ∧ x ≠ c ∧ (indexOf a c x < b ∨ b+d ≤ indexOf a c x)

theorem read {m : ℕ} (hm : 2 ≤ m) (i : Model) (b d x : ℕ) :
    x ∈ atCut m i b d ↔ visible m (left m i) (right m i) b d x := by
  rw [atCut,keep,mem_filter,visible]
  by_cases h : x ∈ row m i
  · rw [index hm i h,present];tauto
  rw [present] at *
  tauto

theorem cards {m : ℕ} (hm : 2 ≤ m) (i : Model) : (row m i).card = 4*m := by
  rw [row,card_sdiff_of_subset (Seven.subset hm i),full,card_range,Seven.size hm]
  omega

theorem lists {m d : ℕ} (hm : 2 ≤ m) (i : Model) (r : Finset ℕ) :
    exactLoss (row m i) r d ↔ ∃ b, b+d ≤ 4*m ∧ r = atCut m i b d := by
  constructor
  · intro h
    obtain ⟨b,fit,e⟩ := every_cut h
    rw [cards hm] at fit
    exact ⟨b,fit,e⟩
  rintro ⟨b,fit,rfl⟩
  exact realized (by rw [cards hm];exact fit)

theorem a {m : ℕ} (hm : 2 ≤ m) (b d x : ℕ) :
    x ∈ atCut m 0 b d ↔ visible m 1 (4*m) b d x := by simp [read hm,right,left]

theorem b {m : ℕ} (hm : 2 ≤ m) (s d x : ℕ) :
    x ∈ atCut m 1 s d ↔ visible m m (3*m+1) s d x := by
  have h : right m 1 = 3*m+1 := by norm_num [right,left];omega
  rw [read hm,h];rfl

theorem c {m : ℕ} (hm : 2 ≤ m) (b d x : ℕ) :
    x ∈ atCut m 2 b d ↔ visible m (2*m) (2*m+1) b d x := by
  have h : right m 2 = 2*m+1 := by norm_num [right,left];omega
  rw [read hm,h];rfl
end ExactCut

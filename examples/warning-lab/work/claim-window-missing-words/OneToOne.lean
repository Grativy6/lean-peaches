import Zoom

namespace Window.Missing
open Finset Window.K Window.Roots Window.Settling Window.Address Stripes.Phase
noncomputable section
open scoped Classical

def rootWord (m L : ℕ) (z : D) :=
  seen m (Scale.free m) L (view L z).val

def images (m L : ℕ) := (places (2*m)).image (rootWord m L)

-- Both requirements matter. A true count of labels can coincide with
-- the root count even when a merged pair is replaced by a false label.
def Faithful (m L d N : ℕ) :=
  words m L d N=images m L ∧ Set.InjOn (rootWord m L) (places (2*m))

variable {m L d N k U : ℕ}

theorem same_image (m L : ℕ) :
    images m L=(locations (2*m) L).image (seen m (Scale.free m) L) := by
  rw [images,locations,image_image]
  rfl

theorem root_map (odd : m%2=1) :
    (images m L).card=(locations (2*m) L).card := by
  rw [same_image]
  apply card_image_of_injOn
  intro a ha b hb e
  have h := agree odd L a b |>.mp e
  have x := small (read_back 0 0 ha)
  have y := small (read_back 0 0 hb)
  rwa [Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at h

theorem image_subset (m L d N : ℕ) : images m L ⊆ words m L d N := by
  rw [same_image,words]
  exact image_mono _ (read_back d N)

theorem honest_iff (odd : m%2=1) :
    Faithful m L d N ↔ (locations (2*m) L).card=(places (2*m)).card ∧
      (support (2*m) L d N).card=(places (2*m)).card := by
  have a := root_map (L:=L) odd
  have b := same_count odd L d N
  have p : Set.InjOn (rootWord m L) (places (2*m)) ↔
      (images m L).card=(places (2*m)).card := card_image_iff.symm
  rw [Faithful,p]
  constructor
  · rintro ⟨e,h⟩
    rw [e] at b
    exact ⟨a.symm.trans h,b.symm.trans h⟩
  · rintro ⟨e,h⟩
    have v := a.trans e
    exact ⟨(eq_of_subset_of_card_le (image_subset _ _ _ _)
      ((b.trans h).trans v.symm).le).symm,v⟩

theorem any_odd (odd : m%2=1) (long : horizon (2*m)≤L)
    (paid : cost (2*m) L≤d) (N : ℕ) :
    Faithful m L d N := by
  have pos : 0<2*m := by omega
  have eq := count_roots pos long paid N
  rw [honest_iff odd]
  exact ⟨by rwa [stabilize pos paid] at eq,eq⟩

theorem carry_count (odd : m%2=1) (long : horizon (2*m)≤L)
    (paid : cost (2*m) L≤d) (N : ℕ) :
    (words m L d N).card + lost (cleared (2*m)) 0 0 (horizon (2*m)) = 2*m := by
  rw [same_count odd,count_roots (by omega) long paid]
  exact total_loss _

theorem stripe (odd : m%2=1)
    (ending : (2*m)%128=14 ∨ (2*m)%128=46 ∨ (2*m)%128=110)
    (long : horizon (2*m)≤L) (paid : cost (2*m) L≤d) (N : ℕ) :
    (words m L d N).card+2≤2*m := by
  rw [same_count odd,count_roots (by omega) long paid]
  apply Stripes.table_bound
  rcases ending with e|e|e
  · apply List.any_eq_true.mpr
    exact ⟨⟨14,7,10,7,12,19,19,20⟩,by simp [Stripes.table],by exact beq_iff_eq.mpr e⟩
  · apply List.any_eq_true.mpr
    exact ⟨⟨46,6,10,7,11,18,18,18⟩,by simp [Stripes.table],by
      apply beq_iff_eq.mpr
      exact (show 2*m%64=46 by omega)⟩
  · apply List.any_eq_true.mpr
    exact ⟨⟨46,6,10,7,11,18,18,18⟩,by simp [Stripes.table],by
      apply beq_iff_eq.mpr
      exact (show 2*m%64=46 by omega)⟩

end
end Window.Missing

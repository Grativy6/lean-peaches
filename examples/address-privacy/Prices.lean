import BoxMass

/- The four entries per report are counted over the full message
   space by BoxMass.aggregate. There are only nine by nine bins. -/
namespace Prices
open BoxMass Binning
variable {k : Nat}

def peak (k g top : Nat) :=
  (∀ i j : Fin 9, sum4 k g i.val j.val ≤ top) ∧ ∃ i j : Fin 9, sum4 k g i.val j.val=top

theorem check (a : Fin k) {g top} (l : g≤1) (p : peak k g top) (m : Nat) :
    Catalog.lossless 16 m (view a g) ↔ top ≤ m := by
  rw [Catalog.exact_size]
  constructor
  · intro h
    obtain ⟨i,j,q⟩ := p.2
    have v := h (i.val,j.val)
    rwa [aggregate a l,q] at v
  intro v z
  obtain ⟨x,y⟩ := z
  by_cases legal : x<9 ∧ y<9
  · rw [aggregate a l]
    exact Nat.le_trans (p.1 ⟨_,legal.1⟩ ⟨_,legal.2⟩) v
  have empty : Catalog.entries 16 (view a g) (x,y)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w q
    obtain ⟨len,e⟩ := Catalog.row.mp q
    have r := Arrival.index a w
    have f := Events.bounded a w
    simp only [view,Prod.mk.injEq,bin] at e
    omega
  rw [empty]
  exact Nat.zero_le _

set_option maxHeartbeats 800000 in
theorem binary_first : peak 2 0 12870 :=
  ⟨by decide,8,4,by decide⟩

set_option maxHeartbeats 800000 in
theorem binary_second : peak 2 1 17875 :=
  ⟨by decide,8,4,by decide⟩

set_option maxHeartbeats 800000 in
theorem many_first : peak 17 0 24859869943085137920 :=
  ⟨by decide,8,7,by decide⟩

set_option maxHeartbeats 800000 in
theorem many_second : peak 17 1 (2^65) :=
  ⟨by decide,8,8,by decide⟩

end Prices

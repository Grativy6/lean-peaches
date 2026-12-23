import AtK
open Stripes Stripes.Tree Window.Settling
example : ¬∃ z, Matches K 0 50 z := by
  have h := address_iff 0
  rw [show address 0 = (50,false) by decide +kernel] at h
  exact h
example : ∃ z, Matches K 0 49 z := by
  have h := address_iff 562949953421312
  rw [show address 562949953421312 = (50,true) by decide +kernel] at h
  have found : ∃! z, Matches K 562949953421312 50 z := h
  obtain ⟨z,⟨root,eq⟩,_⟩ := found
  refine ⟨z,root,(coarsen (by decide : 49≤50) eq).trans ?_⟩
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
  decide +kernel

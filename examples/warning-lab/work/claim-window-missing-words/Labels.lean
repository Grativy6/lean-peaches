import Windows
namespace Window.Missing
open Window.Roots Window.K Window.Warning Window.Address Finset

variable {L d N m k b c : ℕ} {xs : List Seed}

theorem cut_seeds (le : b≤L) (xs : List Seed) :
    (proj xs L).image (fun i => i%2^b)=proj xs b := by
  ext i
  constructor
  · intro h
    obtain ⟨x,xm,rfl⟩ := mem_image.mp h
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp xm)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,rm,(Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)).symm⟩)
  · intro h
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem rm),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)⟩

theorem root_shorter (pos : 0<k) (le : b≤L)
    (st : ∀ d, c≤d → support k L d 0=proj xs L) :
    locations k b=proj xs b := by
  let u := max c (cost k b)
  rw [←stabilize pos (show cost k b ≤ u from le_max_right _ _) 0,
    projection le,st u (le_max_left _ _),cut_seeds le]

theorem sees14 (L : ℕ) :
    (locations 14 L).card=(places 14).card ↔ 5≤L := by
  constructor
  · intro eq
    by_contra! low
    have t := more_addresses (by omega : L≤4) (by decide : 0<14)
    rw [root_shorter (by decide) (by decide : 4≤5) (c:=12) (fun _ h => at14 h 0),
      count14.2.1,eq,(roots14 (by decide : 5≤5)).2] at t
    omega
  · intro le
    exact (roots14 le).1.trans (roots14 le).2.symm

theorem sees46 (L : ℕ) :
    (locations 46 L).card=(places 46).card ↔ 9≤L := by
  constructor
  · intro eq
    by_contra! low
    have t := more_addresses (by omega : L≤8) (by decide : 0<46)
    rw [root_shorter (by decide) (by decide : 8≤9) (c:=11) (fun _ h => at46 h 0),
      count46.2.1,eq,(roots46 (by decide : 9≤9)).2] at t
    omega
  · intro le
    exact (roots46 le).1.trans (roots46 le).2.symm

theorem exact14 (L d N : ℕ) :
    Faithful 7 L d N ↔ 5≤L ∧ 12≤d ∧ L≤d-1 := by
  rw [honest_iff (by decide),show 2*7=14 by rfl,sees14]
  by_cases h : 5≤L
  · rw [(roots14 h).2,count14_iff h]
  simp [h]

theorem exact46 (L d N : ℕ) :
    Faithful 23 L d N ↔ 9≤L ∧ 11≤d ∧ L≤max 9 (d-3) := by
  rw [honest_iff (by decide),show 2*23=46 by rfl,sees46]
  by_cases h : 9≤L
  · rw [(roots46 h).2,count46_iff h]
    rfl
  simp [h]

theorem projected14 (lo : L≤5) (paid : 12≤d) (N : ℕ) :
    support 14 L d N=proj seeds14 L := by
  rw [projection lo,at14 paid,cut_seeds lo]

theorem projected46 (lo : L≤9) (paid : 11≤d) (N : ℕ) :
    support 46 L d N=proj seeds46 L := by
  rw [projection lo,at46 paid,cut_seeds lo]

end Window.Missing

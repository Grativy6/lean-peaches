import SameBranch
namespace Window.Missing
open Window.K Window.Samples Window.Warning Window.Address

theorem half_exact (k : ℕ) :
    2^(2*k) ∣ ways (2*k+1) k ∧ ¬2^(2*k+1) ∣ ways (2*k+1) k := by
  rw [(odd_half k).1]
  exact ⟨dvd_refl _,fun h => (by have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp h;omega)⟩

theorem first14 {n : ℕ} (high : 2^29 ∣ ways n 14) :
    n%2^28≠29%2^28 := by
  obtain ⟨s,h,_⟩ := valid_iff.mp (by decide +kernel : valid 14 3 5 (29,9)=true)
  exact cannot_follow (by decide) h s (by decide : 9≤28) (half_exact 14).2 high

theorem first46 {n : ℕ} (high : 2^93 ∣ ways n 46) :
    n%2^91≠93%2^91 := by
  obtain ⟨s,h,_⟩ := valid_iff.mp (by decide +kernel : valid 46 5 8 (93,15)=true)
  exact cannot_follow (by decide) h s (by decide : 15≤92) (half_exact 46).2 high

theorem copy14 (d N : ℕ) : 29%2^27 ∈ support 14 27 d N := by
  obtain ⟨_,h,a⟩ := valid_iff.mp (by decide +kernel : valid 14 3 5 (29,9)=true)
  have c := sits (by decide) h a (max 28 d) N (by decide : 5≤3+5)
  obtain ⟨n,b,v,e⟩ := support_iff.mp c
  have p := lowers n (le_max_left _ _) v
  exact support_iff.mpr ⟨n,b,lowers n (le_max_right _ _) v,
    same14 (by decide : 12≤28) p (half_exact 14).1 e⟩

theorem copy46 (d N : ℕ) : 93%2^90 ∈ support 46 90 d N := by
  obtain ⟨_,h,a⟩ := valid_iff.mp (by decide +kernel : valid 46 5 8 (93,15)=true)
  have c := sits (by decide) h a (max 92 d) N (by decide : 9≤5+8)
  obtain ⟨n,b,v,e⟩ := support_iff.mp c
  have p := lowers n (le_max_left _ _) v
  have eq := same46 (by decide : 11≤92) p (half_exact 46).1 e
  have base := low_places (by decide : 13≤end46 92) eq
  have st : Stable 46 5 8 (n%stride 5 8) 15 := by
    rw [show n%stride 5 8=93 from base];exact h
  have bit := stay_close (by decide) st le_rfl (by decide : 15≤92) p (half_exact 46).1 base
  exact support_iff.mpr ⟨n,b,lowers n (le_max_right _ _) v,bit⟩

theorem until14 (L d N : ℕ) (deep : 29≤d) :
    (∃ n, N≤n ∧ 2^d ∣ ways n 14 ∧
      seen 7 (Scale.free 7) L n=seen 7 (Scale.free 7) L 29) ↔ L≤27 := by
  constructor
  · rintro ⟨n,_,v,e⟩
    have r := (agree (by decide : 7%2=1) _ _ _).mp e
    exact le_of_not_gt fun l => first14 (lowers n deep v) (low_places l r)
  · intro low
    obtain ⟨n,b,v,e⟩ := support_iff.mp (copy14 d N)
    exact ⟨n,b,v,(agree (by decide) _ _ _).mpr (low_places low e)⟩

theorem until46 (L d N : ℕ) (deep : 93≤d) :
    (∃ n, N≤n ∧ 2^d ∣ ways n 46 ∧
      seen 23 (Scale.free 23) L n=seen 23 (Scale.free 23) L 93) ↔ L≤90 := by
  constructor
  · rintro ⟨n,_,v,e⟩
    have r := (agree (by decide : 23%2=1) _ _ _).mp e
    exact le_of_not_gt fun l => first46 (lowers n deep v) (low_places l r)
  · intro low
    obtain ⟨n,b,v,e⟩ := support_iff.mp (copy46 d N)
    exact ⟨n,b,v,(agree (by decide) _ _ _).mpr (low_places low e)⟩

end Window.Missing

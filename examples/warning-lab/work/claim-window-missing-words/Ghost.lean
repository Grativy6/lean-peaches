import FalseTotals
namespace Window.Missing
open Window.K Window.Address Window.Warning Finset
noncomputable section
open scoped Classical

theorem exact_ten14 (d N : ℕ) : 10∈support 14 7 d N ↔ d≤11 := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨n,b,u,z⟩ := support_iff.mp h
    have e := low_places (by decide : 5≤7)
      (show n%2^7=10%2^7 from z)
    have p : 10∈support 14 5 d N := support_iff.mpr ⟨n,b,u,e⟩
    rw [at14 bad] at p
    exact count14.2.2.2 p
  · intro le
    exact arbitrarily_late (by decide : 14<2*2^3) (lowers _ le extra14) 7 N

theorem exact_ten46 (d N : ℕ) : 10∈support 46 7 d N ↔ d≤10 := by
  constructor
  · intro h
    by_contra! bad
    rw [projected46 (by decide) bad] at h
    exact (by decide +kernel : 10∉proj seeds46 7) h
  · intro le
    exact arbitrarily_late (by decide : 46<2*2^5) (lowers _ le extra46) 7 N

theorem address_vanishes (n k : ℕ) (which : k=14 ∨ k=46) (address : n%128=10) :
    ¬Extra n k := by
  intro hit
  have p := halfway_divides _ _ hit
  have t : 10 ∈ support k 7 (2*k) 0 :=
    support_iff.mpr ⟨n,Nat.zero_le _,p,address⟩
  rcases which with rfl|rfl
  · have := (exact_ten14 _ _).mp t;omega
  · have := (exact_ten46 _ _).mp t;omega

theorem lacks_root14 : 10∉locations 14 4 := by
  rw [root_shorter (by decide) (by decide : 4≤5) (c:=12) (fun _ h => at14 h 0)]
  decide +kernel

theorem lacks_root46 : 10∉locations 46 7 := by
  rw [root_shorter (by decide) (by decide : 7≤9) (c:=11) (fun _ h => at46 h 0)]
  decide +kernel

theorem ten_reading {m L d N : ℕ} (odd : m%2=1) (h : 10∈support (2*m) L d N)
    (bad : 10∉locations (2*m) L) :
    seen m (Scale.free m) L 10 ∈ words m L d N \ images m L := by
  apply mem_sdiff.mpr
  refine ⟨mem_image_of_mem _ h,?_⟩
  rw [same_image]
  intro wrong
  obtain ⟨n,hn,eq⟩ := mem_image.mp wrong
  have u := (agree odd _ _ _).mp eq
  rw [Nat.mod_eq_of_lt (small (read_back 0 0 hn)),Nat.mod_eq_of_lt (small h)] at u
  exact bad (u ▸ hn)

theorem fake10_14 (d N : ℕ) (le : d≤11) :
    seen 7 (Scale.free 7) 4 10 ∈ words 7 4 d N \ images 7 4 := by
  exact ten_reading (by decide)
    (arbitrarily_late (by decide : 14<2*2^3) (lowers _ le extra14) 4 N) lacks_root14

theorem fake10_46 (d N : ℕ) (le : d≤10) :
    seen 23 (Scale.free 23) 7 10 ∈ words 23 7 d N \ images 23 7 :=
  ten_reading (by decide) ((exact_ten46 d N).mpr le) lacks_root46

end
end Window.Missing

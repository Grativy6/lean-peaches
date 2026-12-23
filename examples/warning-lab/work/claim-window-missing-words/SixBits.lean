import Bit101
namespace Window.Missing
open Window.Address Window.K Window.Warning Finset

-- The 44 tags are ordered by the existing seed list. Index zero is
-- reserved for the exceptional row. The remaining values run from 1 to 44.
def tags := seeds46.map (fun z => word9 z.1)
def send (n : ℕ) : ℕ :=
  match ask (word9 n) (fun _ => testBit90 n) with
  | none => 0
  | some w => tags.idxOf w+1

def read (z : ℕ) := if z=0 then none else tags[z-1]?

def Domain (d N n : ℕ) := n=93 ∨ (N≤n ∧ 2^d ∣ ways n 46)

theorem tag_exists {n : ℕ} (high : 2^93 ∣ ways n 46) : word9 n ∈ tags := by
  have mem : n%2^9∈support 46 9 93 0 := support_iff.mpr ⟨n,Nat.zero_le _,high,rfl⟩
  rw [at46 (by decide)] at mem
  obtain ⟨z,h,e⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact List.mem_map.mpr ⟨z,h,(agree (by decide : 23%2=1) _ _ _).mpr e⟩

theorem pack {n d N : ℕ} (lo : 93≤d) (h : Domain d N n) :
    send n<45 ∧ read (send n)=label n := by
  rw [send,run]
  rcases h with rfl|⟨_,g⟩
  · rw [special]
    exact ⟨by decide,rfl⟩
  have high := lowers _ lo g
  have it := List.idxOf_lt_length_iff.mpr (tag_exists high)
  have len : tags.length=44 := by rw [tags,List.length_map];rfl
  rw [deep_label high]
  change tags.idxOf (word9 n)+1<45 ∧ read (tags.idxOf (word9 n)+1)=some (word9 n)
  exact ⟨by omega,by simp only [read,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
    List.getElem?_eq_getElem it,List.getElem_idxOf it]⟩

theorem actual_code {n r : ℕ} (a : Extra n 46) (b : Extra r 46) :
    send n<45 ∧ (send n=send r ↔ n=r) := by
  have take {x} (p : Extra x 46) : Domain 93 0 x := by
    by_cases e : x=93
    · exact .inl e
    · exact .inr ⟨Nat.zero_le _,other_power ⟨p,e⟩⟩
  have s := pack le_rfl (take a)
  have t := pack le_rfl (take b)
  exact ⟨s.1,fun e => identifies a b (s.2.symm.trans ((congrArg read e).trans t.2)),congrArg send⟩

def Capacity (d N b : ℕ) :=
  ∃ encoder : ℕ → Fin (2^b), ∃ decoder : Fin (2^b) → Option ℕ,
    ∀ n, Domain d N n → decoder (encoder n)=label n

theorem bits_iff (d N b : ℕ) (lo : 93≤d) : Capacity d N b ↔ 6≤b := by
  constructor
  · rintro ⟨e,f,h⟩
    have sub : catalogue d N ⊆ Finset.univ.image f := by
      intro w mem
      obtain ⟨n,u,rfl⟩ := (catalogue_iff lo _).mp mem
      exact mem_image.mpr ⟨e n,mem_univ _,h n u⟩
    have q := (card_le_card sub).trans Finset.card_image_le
    rw [forty_five _ _ lo,card_univ,Fintype.card_fin] at q
    by_contra! l
    have z := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤5)
    omega
  · intro enough
    refine ⟨fun n => ⟨send n%2^b,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      fun z => read z.val,fun n h => ?_⟩
    have bound := Nat.pow_le_pow_right (by decide : 0<2) enough
    have eq := pack lo h
    simpa only [Nat.mod_eq_of_lt (by omega : send n<2^b)] using eq.2

end Window.Missing

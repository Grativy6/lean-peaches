import SingleFailures
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}


variable {S : Finset ℕ}

theorem core_screen : keep coreIDs b ↔ b%ceiling ∈ labels17 := by
  refine ⟨survivors,fun h => ?_⟩
  obtain ⟨_,base,more⟩ := new_five.2.2 _ h
  rw [Nat.mod_mod_of_dvd _ (by decide : period∣ceiling)] at base
  rw [all_periodic joint_period] at more
  refine ⟨base,fun q bad yes => ?_⟩
  split at more
  · rw [more] at bad;contradiction
  have m : q∈({739,821} : Finset ℕ) := more ▸ List.mem_toFinset.mpr bad
  rw [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact roster.2.1 yes
  exact roster.2.2.1 yes

theorem every_single (ok : sufficient S) : coreIDs ⊆ S := by
  intro q member
  rw [←roster.2.2.2.2] at member
  obtain ⟨w,inList,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  obtain ⟨low,high,bad⟩ := single_witnesses w inList
  by_contra miss
  apply high
  apply ok
  refine ⟨low,fun p hp => ?_⟩
  rw [bad,List.mem_singleton] at hp
  rwa [hp]

theorem one_needed (ok : sufficient S) : 739∈S ∨ 821∈S := by
  have witness : ∃ t∈labels17, t∉initial := by decide +kernel
  obtain ⟨t,h,ne⟩ := witness
  obtain ⟨lt,base,pair⟩ := new_five.2.2 t h
  rw [ite_eq_right ne] at pair
  by_contra neither
  apply ne
  rw [←Nat.mod_eq_of_lt lt]
  apply ok
  refine ⟨base,fun p hp member => neither ?_⟩
  have r : p∈({739,821} : Finset ℕ) := pair ▸ List.mem_toFinset.mpr hp
  rw [mem_insert,mem_singleton] at r
  rcases r with rfl|rfl
  · exact Or.inl member
  exact Or.inr member

/-- Exact classification among subsets of these 171 named panels, given the old labels. -/
theorem sufficient_iff :
    sufficient S ↔ coreIDs⊆S ∧ (739∈S ∨ 821∈S) := by
  refine ⟨fun ok => ⟨every_single ok,one_needed ok⟩,?_⟩
  rintro ⟨sub,choice⟩ b h
  by_contra miss
  have w := survivors (shrink sub h)
  have pair := (new_five.2.2 _ w).2.2
  rw [ite_eq_right miss,all_periodic joint_period] at pair
  have fail : ∀ q∈({739,821} : Finset ℕ), q∉S := by
    intro q hx
    rw [←pair,List.mem_toFinset] at hx
    exact h.2 _ hx
  rcases choice with a|b
  · exact fail 739 (by decide) a
  exact fail 821 (by decide) b

theorem minimum_panels : IsLeast {c | ∃ S, sufficient S ∧ S.card=c} 170 := by
  constructor
  · refine ⟨insert 739 coreIDs,sufficient_iff.mpr
      ⟨subset_insert ..,Or.inl (mem_insert_self ..)⟩,?_⟩
    rw [card_insert_of_notMem roster.2.1,roster.1]
  rintro c ⟨T,good,rfl⟩
  have s := every_single good
  rcases one_needed good with h|h
  · have bound := card_le_card (insert_subset h s)
    rwa [card_insert_of_notMem roster.2.1,roster.1] at bound
  have bound := card_le_card (insert_subset h s)
  rwa [card_insert_of_notMem roster.2.2.1,roster.1] at bound

theorem five_left :
    (labels17.toFinset \ initial.toFinset).card=5 ∧
    ((labels17.toFinset \ initial.toFinset).image (·%period)).card=4 := by
  decide +kernel

theorem still_exact (sub : coreIDs⊆S) :
    (739∈S ∨ 821∈S) → (keep S b ↔ b%ceiling ∈ initial) := by
  intro chosen
  refine ⟨fun a => sufficient_iff.mpr ⟨sub,chosen⟩ a,fun h => ?_⟩
  have w : b%ceiling ∈ labels17 := List.mem_append_left _ h
  obtain ⟨_,base,all⟩ := new_five.2.2 _ w
  rw [Nat.mod_mod_of_dvd _ (by decide : period∣ceiling)] at base
  rw [ite_eq_left h, all_periodic joint_period] at all
  exact ⟨base,fun _ mem => by rw [all] at mem;contradiction⟩

end Window.Hundred

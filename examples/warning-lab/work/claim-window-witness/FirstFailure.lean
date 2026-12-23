import InfiniteRange
namespace Window.Witness
open Window.K Window.Warning Window.Slots Window.Samples Finset

theorem lone {x y : ℕ} (hx : strong x) (hy : strong y) (eq : x%16=y%16) : x=y := by
  have order {a b : ℕ} (ha : strong a) (hb : strong b)
      (same : a%16=b%16) (lt : a<b) : False := by
    obtain ⟨near,lo⟩ := agree ha hb lt same
    rcases lt_or_ge b.log2 (384*a.log2) with low|high
    · exact nine_ranges ha hb near lo low
    · exact infinite_range ha hb near high
  exact le_antisymm (le_of_not_gt (order hy hx eq.symm)) (le_of_not_gt (order hx hy eq))

theorem single_occupancy : Set.InjOn (fun n : ℕ => n%16) {n | strong n} :=
  fun _ hx _ hy eq => lone hx hy eq

theorem sixteen_places (s : Finset ℕ) (hs : ∀ n∈s, strong n) : s.card≤16 := by
  rw [←card_range 16]
  exact card_le_card_of_injOn (fun n => n%16) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
    (fun _ hx _ hy eq => lone (hs _ hx) (hs _ hy) eq)

set_option exponentiation.threshold 1200000 in
theorem every_extra {n : ℕ} (hit : Extra n 16) (other : n≠33) : strong n := by
  have hi := (next16 n hit other).1
  have gt := (power_iff _ _).mp hit
  have big : 1048572≤n.log2 := (Nat.le_log2 (by omega : n≠0)).mpr hi
  exact ⟨gt.1,at_hit hit (by change 10*n.log2+96≤16*n.log2;omega)⟩

-- A failed candidate with enough zeros settles its entire branch.
-- The rule does not require knowing whether it is the first such row.
theorem shuts {x : ℕ} (hx : strong x) (miss : ¬Extra x 16) (y : ℕ)
    (same : x%16=y%16) : Extra y 16 ↔ y=33 := by
  constructor
  · intro h
    by_contra ne
    exact miss ((lone hx (every_extra h ne) same).symm ▸ h)
  · rintro rfl
    exact halfway 16

theorem one_hit_if_covered
    (check : ∀ i : Fin 16, ∃ n, n%16=i.val ∧ strong n ∧ ¬Extra n 16) (y : ℕ) :
    Extra y 16 ↔ y=33 := by
  obtain ⟨n,e,h,miss⟩ := check ⟨y%16,Nat.mod_lt _ (by decide)⟩
  exact shuts h miss y e

-- Count the exceptional rows with an elementary bound on the
-- combined list, even before their identities are known.
theorem all_places (s : Finset ℕ)
    (ok : ∀ n∈s, Extra n 16 ∨ strong n) : s.card≤17 := by
  have le : (s.erase 33).card≤16 := by
    apply sixteen_places
    intro n h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact (ok n mem).elim (fun hit => every_extra hit ne) id
  by_cases h : 33∈s
  · rw [card_erase_of_mem h] at le
    omega
  · rw [erase_eq_of_notMem h] at le
    omega

end Window.Witness

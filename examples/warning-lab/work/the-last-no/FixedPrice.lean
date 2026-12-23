import FullTail

namespace LastStep
open EarnedShelf.Gremlin

def bill (n : Nat) := if n=7 then 0 else if n≤15 then 1 else n-7

def tail (n : Nat) := (List.range (n-7)).map (·+8)

theorem in_tail (n i : Nat) : i∈tail n ↔ 8≤i ∧ i≤n := by
  rw [tail,List.mem_map]
  constructor
  · rintro ⟨a,h,e⟩
    rw [List.mem_range] at h
    omega
  · intro h
    exact ⟨i-8,List.mem_range.mpr (by omega),by omega⟩

theorem no_repeat (n : Nat) : (tail n).Nodup := by
  exact List.nodup_range.map (·+8) (fun _ _ ne h => ne (Nat.add_right_cancel h))

theorem unskippable {a b : List Nat} (nd : a.Nodup) (copies : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have keep : i ∈ b := copies List.mem_cons_self
    have sub : a ⊆ b.erase i := by
      intro j mem
      exact List.mem_erase_of_ne (by intro e;exact no (e ▸ mem))
        |>.mpr (copies (List.mem_cons_of_mem _ mem))
    have small := ih rest sub
    have pos := List.length_pos_of_mem keep
    rw [List.length_erase_of_mem keep] at small
    rw [List.length_cons]
    omega

theorem fixed_price {n : Nat} (lo : 7≤n) (budget : Nat) :
    (∃ see : List Nat, see.length≤budget ∧ Plan n see) ↔ bill n≤budget := by
  by_cases seven : n=7
  · subst n
    exact iff_of_true ⟨[],Nat.zero_le _,seven_already⟩ (Nat.zero_le _)
  have start : 8≤n := by omega
  rw [bill,ite_eq_right seven]
  by_cases small : n≤15
  · rw [ite_eq_left small]
    constructor
    · rintro ⟨xs,cost,p⟩
      have := List.length_pos_of_mem (must_eight start p)
      omega
    · intro afford
      exact ⟨[8],afford,(exact_plan start).mpr ⟨by simp,fun h => by omega⟩⟩
  rw [ite_eq_right small]
  constructor
  · rintro ⟨xs,cost,p⟩
    have h : tail n ⊆ xs := by
      intro i hi
      obtain ⟨l,r⟩ := (in_tail _ _).mp hi
      by_cases e : i=8
      · subst i;exact must_eight start p
      exact tail_needed (by omega : 16≤n) p (by omega) r
    have price := unskippable (no_repeat n) h
    rw [tail,List.length_map,List.length_range] at price
    omega
  · intro afford
    refine ⟨tail n,by simpa only [tail,List.length_map,List.length_range] using afford,?_⟩
    exact (exact_plan start).mpr ⟨(in_tail _ _).mpr ⟨by decide,start⟩,
      fun _ _ h v => (in_tail _ _).mpr ⟨by omega,v⟩⟩

end LastStep

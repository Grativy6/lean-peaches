import Fixed

/-! The zero-based index in a sorted source skips its natural gaps.
This argument works for any finite set of natural numbers. -/
namespace ExactCut
open Finset Seven

def rank (s : Finset ℕ) (x : ℕ) := (s.filter (· < x)).card
def keep (s : Finset ℕ) (b d : ℕ) :=
  s.filter (fun x => rank s x < b ∨ b+d ≤ rank s x)

def exactLoss (s r : Finset ℕ) (d : ℕ) :=
  stretch d s r ∧ (s \ r).card = d

variable {s r : Finset ℕ} {x y b d : ℕ}

theorem increasing (hx : x ∈ s) (lt : x < y) : rank s x < rank s y := by
  have h : s.filter (· < x) ⊆ s.filter (· < y) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 lt⟩
  exact card_lt_card ((ssubset_iff_of_subset h).mpr ⟨x,mem_filter.mpr ⟨hx,lt⟩,by simp⟩)

theorem below (hx : x ∈ s) : rank s x < s.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset (· < x) s)).mpr ⟨x,hx,by simp⟩)

theorem inject (s : Finset ℕ) : Set.InjOn (rank s) ↑s := by
  intro x hx y hy eq
  rcases lt_trichotomy x y with h|h|h
  · exact ((increasing hx h).ne eq).elim
  · exact h
  exact ((increasing hy h).ne eq.symm).elim

theorem all_ranks (s : Finset ℕ) : s.image (rank s) = range s.card := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun x hx => mem_range.mpr (below hx)
  rw [card_range,card_image_of_injOn (inject s)]

theorem removed : x ∈ s \ keep s b d ↔ x ∈ s ∧ b ≤ rank s x ∧ rank s x < b+d := by
  simp [keep]
  tauto

theorem realized (fits : b+d ≤ s.card) : exactLoss s (keep s b d) d := by
  have img : (s \ keep s b d).image (rank s) = Ico b (b+d) := by
    ext v
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (removed.mp h).2
    intro h
    have mem : v ∈ s.image (rank s) := by
      rw [all_ranks,mem_range];omega
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact ⟨x,removed.mpr ⟨hx,h⟩,rfl⟩
  have eq : (s \ keep s b d).card = d := by
    rw [← card_image_of_injOn ((inject s).mono (show ↑(s \ keep s b d) ⊆ (↑s : Set ℕ) from
      fun _ h => (mem_sdiff.mp h).1)),img,Nat.card_Ico]
    omega
  refine ⟨⟨⟨filter_subset _ _,eq.le⟩,?_⟩,eq⟩
  intro a c ha hc v hv l u hit
  obtain ⟨ha',p,_⟩ := removed.mp ha
  have q := (removed.mp hc).2.2
  have ll : rank s a ≤ rank s v := l.eq_or_lt.elim (fun t => by rw [t]) fun t => (increasing ha' t).le
  have uu : rank s v ≤ rank s c := u.eq_or_lt.elim (fun t => by rw [t]) fun t => (increasing hv t).le
  have := (mem_filter.mp hit).2
  omega

theorem every_cut (h : exactLoss s r d) : ∃ b, b+d ≤ s.card ∧ r = keep s b d := by
  let lost := s \ r
  have sub : r ⊆ s := h.1.1.1
  have size : lost.card = d := h.2
  by_cases zero : d = 0
  · have same := eq_of_subset_of_card_le sub (by
      have e := card_sdiff_of_subset sub
      change lost.card = _ at e
      omega)
    refine ⟨0,by omega,?_⟩
    simp [zero,same,keep]
  have live := card_pos.mp (show 0 < lost.card by omega)
  let a := lost.min' live
  let c := lost.max' live
  have lo : a ∈ s \ r := lost.min'_mem live
  have hi : c ∈ s \ r := lost.max'_mem live
  have inside (x : ℕ) (hx : x ∈ s) :
      x ∈ lost ↔ rank s a ≤ rank s x ∧ rank s x ≤ rank s c := by
    constructor
    · intro hx'
      have l : a ≤ x := lost.min'_le _ hx'
      have u : x ≤ c := lost.le_max' _ hx'
      exact ⟨l.eq_or_lt.elim (fun t => by rw [t]) fun t => (increasing (mem_sdiff.mp lo).1 t).le,
        u.eq_or_lt.elim (fun t => by rw [t]) fun t => (increasing hx t).le⟩
    intro p
    refine mem_sdiff.mpr ⟨hx,h.1.2 a c lo hi _ hx ?_ ?_⟩
    · exact le_of_not_gt fun lt => (increasing hx lt).not_ge p.1
    exact le_of_not_gt fun lt => (increasing (mem_sdiff.mp hi).1 lt).not_ge p.2
  have img : lost.image (rank s) = Icc (rank s a) (rank s c) := by
    ext v
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (inside x (mem_sdiff.mp hx).1).mp hx
    intro t
    have mem : v ∈ s.image (rank s) := by
      rw [all_ranks,mem_range]
      exact t.2.trans_lt (below (mem_sdiff.mp hi).1)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact ⟨x,(inside x hx).mpr t,rfl⟩
  have len := congrArg Finset.card img
  rw [Nat.card_Icc,card_image_of_injOn ((inject s).mono (show ↑lost ⊆ (↑s : Set ℕ)
    from fun _ h => (mem_sdiff.mp h).1))] at len
  have last := below (mem_sdiff.mp hi).1
  have endpt : rank s a+d = rank s c+1 := by omega
  refine ⟨rank s a,by omega,?_⟩
  ext x
  rw [keep,mem_filter,endpt]
  by_cases hx : x ∈ s
  · constructor
    · intro hx'
      refine ⟨hx,?_⟩
      by_contra! bad
      exact (mem_sdiff.mp ((inside x hx).mpr ⟨bad.1,by omega⟩)).2 hx'
    intro ht
    by_contra nr
    have t := (inside x hx).mp (mem_sdiff.mpr ⟨hx,nr⟩)
    omega
  exact iff_of_false (fun z => hx (sub z)) (fun z => hx z.1)
end ExactCut

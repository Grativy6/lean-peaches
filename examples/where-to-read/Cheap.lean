import Blind

/-! Recover the prime from the number alone, using the reading 1 for
one designated label. A second construction uses only the gap to select. -/
namespace PrimeWorkshop.Column
open Handle

variable {N b i s : ℕ}

theorem third : next 2 = 3 := by
  have := soon (by decide : 2 < 3) Nat.prime_three
  have := (after 2).1
  omega

theorem fifth : next 3 = 5 := by
  have top := soon (by decide : 3 < 5) (by norm_num)
  obtain ⟨lo,h⟩ := after 3
  have ne : next 3 ≠ 4 := fun e => (by norm_num : ¬Nat.Prime 4) (e ▸ h)
  omega

theorem seventh : next 5 = 7 := by
  have top := soon (by decide : 5 < 7) (by norm_num)
  obtain ⟨lo,h⟩ := after 5
  have ne : next 5 ≠ 6 := fun e => (by norm_num : ¬Nat.Prime 6) (e ▸ h)
  omega

theorem first : next 1 = 2 := by
  have := soon (by decide : 1 < 2) Nat.prime_two
  have := (after 1).1
  omega

theorem listed (small : s ≤ N) (pr : s.Prime) (bound : next s = i+1) : i ∈ menu N :=
  Finset.mem_image.mpr ⟨s,Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨small,pr⟩),
    by rw [last,bound];rfl⟩

theorem one_less (h : i ∈ menu N) :
    ((menu N).erase i).card ≤ Nat.primeCounting N := by
  have le : (menu N).card ≤ (starts N).card := Finset.card_image_le
  rw [count] at le
  have eq := Finset.card_erase_add_one h
  omega

theorem skip_two (lo : 3 ≤ N) :
    covers (works (exceptOne 3)) N ((menu N).erase 2) := by
  intro x cap pre
  by_cases skip : last (ask x) = 2
  · have start : ask x = 2 := by
      have low := (query_first x).1.1
      have high := (after (ask x)).1
      unfold last at skip
      by_contra ne
      rw [show ask x = 1 by omega,first] at skip
      contradiction
    have size : 2 < x.p := start ▸ (show ask x < x.p from x.ok.2.2)
    by_cases three : x.p = 3
    · have one : 1 ∈ menu N :=
        Finset.mem_image.mpr ⟨1,Finset.mem_insert_self ..,by simp [last,first]⟩
      have known : reading x.n x.g 1 = 1 := by
        have idx : gap x = 1 := by unfold ask at start;omega
        rwa [clear,prior,idx] at pre
      exact ⟨1,Finset.mem_erase.mpr ⟨by decide,one⟩,by decide,
        by have := x.ok.2;omega,by simp [exceptOne,known,three]⟩
    have four : x.p ≠ 4 := fun h => (by norm_num : ¬Nat.Prime 4) (h ▸ x.ok.1)
    exact ⟨4,Finset.mem_erase.mpr ⟨by decide,listed lo Nat.prime_three fifth⟩,
      ordinary pre (band.mpr ⟨by omega,by omega⟩)⟩
  exact ⟨_,Finset.mem_erase.mpr ⟨skip,pick_mem x cap⟩,ordinary pre (pick x)⟩

theorem blind_price (lo : 3 ≤ N) : blind N b ↔ Nat.primeCounting N ≤ b := by
  constructor
  · rintro ⟨dec,L,le,h⟩
    exact (blind_lower (by omega) h).trans le
  have two := listed (by omega : 2 ≤ N) Nat.prime_two third (i:=2)
  exact fun le => ⟨_,_,(one_less two).trans le,skip_two lo⟩

/-- A single output position cannot serve both possible starting positions. -/
theorem price_two : blind 2 b ↔ 2 ≤ b := by
  constructor
  · rintro ⟨f,L,le,ok⟩
    have one : 1 ∈ L := by
      obtain ⟨j,m,jpos,lt,_⟩ := ok (tight 1 (by decide)) (by rw [tight_ask];decide)
        (tight_clear (by decide))
      simp [tight,first] at lt
      rwa [show j = 1 by omega] at m
    by_contra! bad
    have only : L = {1} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr one)
        (by rw [Finset.card_singleton];omega)).symm
    have atOne (p : ℕ) (pr : p.Prime) (lt : 2 < p) : f 1 = p := by
      let w : Case := ⟨p+1,p,p,⟨pr,by omega,by omega⟩,dvd_refl _⟩
      have pre : clear w := (pr.coprime_iff_not_dvd.mpr (edge w.ok).1).gcd_eq_one
      obtain ⟨i,mem,_,_,r⟩ := ok w (by simp [ask,gap,w]) pre
      rw [only,Finset.mem_singleton] at mem
      subst i
      have read : reading w.n w.g 1 = 1 := by simpa [clear,prior,gap,w] using pre
      rw [read] at r
      exact r
    have := atOne 3 Nat.prime_three (by decide)
    have := atOne 5 (by norm_num) (by decide)
    omega
  intro le
  refine ⟨id,Finset.Icc 1 2,by simpa using le,?_⟩
  exact fun x cap pre => ⟨_,Finset.mem_Icc.mpr ⟨(query_first x).1.1,cap⟩,first_raw pre⟩

#print axioms blind_price
end PrimeWorkshop.Column

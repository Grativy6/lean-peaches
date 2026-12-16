import Horizon

/-! Small budgets on Pascal row 210. The labels count distinct primes
available for a later gcd-one decision. -/
namespace PrimeWorkshop.Horizon
open FourColumns

def six : Finset ℕ := {2,3,5,7,19,41}
def five : Finset ℕ := {2,3,5,7,19}

theorem test_upper (n : ℕ) (ps : List ℕ) (good : ∀ p ∈ ps, Nat.Prime p)
    (check : scan ps (fun _ => false) n 0 = true) : serves n ps.toFinset := by
  intro I v bad
  by_contra! no
  have inc : I.map coefficient ⊆ columns := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact inside _ (v.2 _ hi)
  have stop : ∀ p ∈ ps, ¬p ∣ panel I :=
    fun p hp => no p (List.mem_toFinset.mpr hp) (good _ hp)
  have h := sound ps (fun _ => false) n 0 check _ inc (by simpa using v.1) stop
  exact bad (h.resolve_right (by decide))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_checks :
    serves 0 {2} ∧ serves 1 {2,7} ∧ serves 2 {2,7,19} ∧ serves 3 six := by
  have h0 := test_upper 0 [2] (by decide) (by decide +kernel)
  have h1 := test_upper 1 [2,7] (by decide) (by decide +kernel)
  have h2 := test_upper 2 [2,7,19] (by decide) (by decide +kernel)
  have h3 := test_upper 3 [2,7,19,3,5,41] (by decide) (by decide +kernel)
  exact ⟨by simpa using h0,by simpa using h1,by simpa using h2,
    by rw [show six = [2,7,19,3,5,41].toFinset by decide];exact h3⟩

variable {D : Finset ℕ}

theorem zero_floor (ok : serves 0 D) : 1 ≤ D.card := by
  obtain ⟨p,hp,_,_⟩ := ok [] (by unfold valid;decide) (by decide)
  exact Finset.card_pos.mpr ⟨p,hp⟩

theorem one_floor (ok : serves 1 D) : 2 ≤ D.card := by
  by_contra! h
  have small : D.card ≤ 1 := by omega
  obtain ⟨p,hp,prime,_⟩ := ok [1] (by unfold valid;decide) (by decide)
  have all (I : List ℕ) (yes : valid 1 I) (ne : panel I ≠ 1) : p ∣ panel I := by
    obtain ⟨q,hq,_,d⟩ := ok _ yes ne
    rwa [Finset.card_le_one.mp small q hq p hp] at d
  have d := Nat.dvd_gcd (all [1] (by unfold valid;decide) (by decide +kernel))
    (Nat.dvd_gcd (all [5] (by unfold valid;decide) (by decide +kernel))
      (Nat.dvd_gcd (all [7] (by unfold valid;decide) (by decide +kernel))
        (all [18] (by unfold valid;decide) (by decide +kernel))))
  apply prime.not_dvd_one
  exact (show Nat.gcd (panel [1]) (Nat.gcd (panel [5]) (Nat.gcd (panel [7]) (panel [18]))) = 1
    by decide +kernel) ▸ d

theorem three_from (ok : serves 2 D) (p : ℕ) (hp : p ∈ D)
    (I J : List ℕ) (vi : valid 2 I) (vj : valid 2 J)
    (hi : panel I ≠ 1) (hj : panel J ≠ 1)
    (mi : ¬p ∣ panel I) (mj : ¬p ∣ panel J)
    (pair : Nat.gcd (panel I) (panel J) = 1) : 3 ≤ D.card := by
  obtain ⟨q,hq,pr,di⟩ := ok I vi hi
  obtain ⟨u,hu,_,dj⟩ := ok J vj hj
  have a : p ≠ q := fun eq => mi (eq.symm ▸ di)
  have b : p ≠ u := fun eq => mj (eq.symm ▸ dj)
  have c : q ≠ u := fun eq => pr.not_dvd_one (by rw [←pair];exact Nat.dvd_gcd di (eq.symm ▸ dj))
  have sub : ({p,q,u} : Finset ℕ) ⊆ D :=
    Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hu))
  have size : ({p,q,u} : Finset ℕ).card = 3 := by simp [a,b,c]
  have h := Finset.card_le_card sub
  rwa [size] at h

theorem two_floor (ok : serves 2 D) : 3 ≤ D.card := by
  obtain ⟨p,hp,pr,d⟩ := ok [1,7] (by unfold valid;decide) (by decide +kernel)
  have fact : panel [1,7] = PrimeRoutes.code {2,3,5} := by decide +kernel
  rw [fact] at d
  have valid3 : PrimeRoutes.valid {2,3,5} := by unfold PrimeRoutes.valid;decide
  have q := (PrimeRoutes.named valid3 pr).mp d
  simp only [Finset.mem_insert,Finset.mem_singleton] at q
  rcases q with rfl|rfl|rfl
  · apply three_from ok 2 hp [1,80] [7,18] <;> try unfold valid
    all_goals decide +kernel
  · apply three_from ok 3 hp [1,30] [7,18] <;> try unfold valid
    all_goals decide +kernel
  apply three_from ok 5 hp [1,30] [7,80] <;> try unfold valid
  all_goals decide +kernel

theorem five_forced (ok : serves 3 D) : five ⊆ D := by
  intro p hp
  have h : ∀ q ∈ five, Nat.Prime q ∧ valid 3 (witness q) ∧ panel (witness q) = q := by
    unfold valid
    decide +kernel
  obtain ⟨pr,v,e⟩ := h p hp
  exact force ok _ v pr e

theorem three_floor (ok : serves 3 D) :
    6 ≤ D.card ∧ (D.card = 6 → D = six) := by
  have base := five_forced ok
  let extra := D \ five
  have fresh (j : ℕ) (mem : j ∈ ([7,49,56,105] : List ℕ)) :
      ∃ p ∈ extra, p.Prime ∧ p ∣ panel [39,80,j] := by
    have check : ∀ i ∈ ([7,49,56,105] : List ℕ),
        valid 3 [39,80,i] ∧ panel [39,80,i] ≠ 1 ∧ ∀ p ∈ five, ¬p ∣ panel [39,80,i] := by
      unfold valid
      decide +kernel
    obtain ⟨v,ne,no⟩ := check j mem
    obtain ⟨p,hp,pr,d⟩ := ok _ v ne
    exact ⟨p,Finset.mem_sdiff.mpr ⟨hp,fun h => no p h d⟩,pr,d⟩
  obtain ⟨p,hp,pr,_⟩ := fresh 7 (by simp)
  have count : extra.card = D.card - 5 := by
    unfold extra
    rw [Finset.card_sdiff_of_subset base,show five.card=5 by decide]
  have pos : 0 < extra.card := Finset.card_pos.mpr ⟨p,hp⟩
  refine ⟨by omega,?_⟩
  intro opt
  have small : extra.card ≤ 1 := by omega
  have all (j : ℕ) (mem : j ∈ ([7,49,56,105] : List ℕ)) : p ∣ panel [39,80,j] := by
    obtain ⟨q,hq,_,d⟩ := fresh j mem
    rwa [Finset.card_le_one.mp small q hq p hp] at d
  have d := Nat.dvd_gcd (all 7 (by simp))
    (Nat.dvd_gcd (all 49 (by simp)) (Nat.dvd_gcd (all 56 (by simp)) (all 105 (by simp))))
  rw [show Nat.gcd (panel [39,80,7]) (Nat.gcd (panel [39,80,49])
    (Nat.gcd (panel [39,80,56]) (panel [39,80,105]))) = 41 by decide +kernel] at d
  have e := ((by decide : Nat.Prime 41).dvd_iff_eq pr.ne_one).mp d
  have sub : six ⊆ D := by
    rw [show six = insert 41 five by decide,e]
    exact Finset.insert_subset (Finset.mem_sdiff.mp hp).1 base
  exact (Finset.eq_of_subset_of_card_le sub (by rw [opt];decide)).symm

end PrimeWorkshop.Horizon

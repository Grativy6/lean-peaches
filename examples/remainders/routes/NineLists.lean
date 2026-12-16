import FiveColumns

/-! A complete description of the cheapest five-column prime tests on row 210. -/
namespace PrimeWorkshop.FiveColumns
open FourColumns

def legal5 (I : List ℕ) := I.length ≤ 5 ∧ ∀ i ∈ I, 0 < i ∧ i < 210
def covers5 (D : Finset ℕ) :=
  ∀ I, legal5 I → panel I ≠ 1 → ∃ p ∈ D, p.Prime ∧ p ∣ panel I
def needed := ten.toFinset
def u : Finset ℕ := {29,67}
def v : Finset ℕ := {29,191,193,197,199}
def w : Finset ℕ := {67,191,193,197,199}
def trials : List (Finset ℕ) := [u,v,w]
def options5 : List (Finset ℕ) :=
  [{29,67},{29,191},{29,193},{29,197},{29,199},{67,191},{67,193},{67,197},{67,199}]

theorem find41 : legal5 [66,7,103,25,39] ∧ panel [66,7,103,25,39] = 41 := by
  unfold legal5
  decide +kernel

theorem tests :
    (legal5 [10,39,46,66,105] ∧ panel [10,39,46,66,105] = PrimeRoutes.code u) ∧
    (legal5 [25,39,67,82,105] ∧ panel [25,39,67,82,105] = PrimeRoutes.code v) ∧
    (legal5 [25,39,44,64,105] ∧ panel [25,39,44,64,105] = PrimeRoutes.code w) := by
  unfold legal5
  decide +kernel

theorem trial_facts : ∀ a ∈ trials, PrimeRoutes.valid a ∧ PrimeRoutes.code a ≠ 1 := by
  unfold PrimeRoutes.valid
  decide +kernel

theorem forced_ten {D : Finset ℕ} (ok : covers5 D) : needed ⊆ D := by
  intro p hp
  have key : p ∈ forced ∨ p = 41 := by simpa [needed,ten,or_comm] using hp
  rcases key with h|rfl
  · obtain ⟨prime,yes,eq⟩ := table p h
    obtain ⟨q,mem,pq,d⟩ := ok _ ⟨yes.1.trans (by decide),yes.2⟩
      (by rw [eq];exact prime.ne_one)
    rw [eq] at d
    exact ((prime.dvd_iff_eq pq.ne_one).mp d).symm ▸ mem
  obtain ⟨q,mem,pq,d⟩ := ok _ find41.1 (by rw [find41.2];decide)
  rw [find41.2] at d
  exact (((by decide : Nat.Prime 41).dvd_iff_eq pq.ne_one).mp d) ▸ mem

theorem trial_needed {D : Finset ℕ} (ok : covers5 D) (a : Finset ℕ) (m : a ∈ trials) :
    ∃ p ∈ a, p ∈ D := by
  have cert : ∃ I, legal5 I ∧ panel I = PrimeRoutes.code a := by
    simp only [trials,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨_,tests.1⟩
    · exact ⟨_,tests.2.1⟩
    exact ⟨_,tests.2.2⟩
  obtain ⟨I,yes,e⟩ := cert
  have facts := trial_facts a m
  obtain ⟨p,hp,prime,d⟩ := ok I yes (by rw [e];exact facts.2)
  rw [e] at d
  exact ⟨p,(PrimeRoutes.named facts.1 prime).mp d,hp⟩

theorem exception5 (ids : List ℕ) (ok : legal5 ids) (bad : panel ids ≠ 1)
    (avoid : ∀ p ∈ ten, ¬p ∣ panel ids) :
    ∃ a ∈ trials, PrimeRoutes.code a ∣ panel ids := by
  have inc : ids.map coefficient ⊆ columns := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact inside i (ok.2 i hi)
  have h := (sound ten triple 5 0 checked _ inc (by simpa using ok.1) avoid).resolve_left bad
  change triple (panel ids) = true at h
  simp only [triple,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero] at h
  rcases h with ⟨a,b⟩|⟨c,a|b⟩
  · refine ⟨u,by simp [trials],?_⟩
    rw [show PrimeRoutes.code u = 29*67 by decide +kernel]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b
  · refine ⟨v,by simp [trials],?_⟩
    rw [show PrimeRoutes.code v = 29*tailCode by decide +kernel]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a c
  refine ⟨w,by simp [trials],?_⟩
  rw [show PrimeRoutes.code w = 67*tailCode by decide +kernel]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) b c

theorem iff_five (D : Finset ℕ) :
    covers5 D ↔ needed ⊆ D ∧ ∀ a ∈ trials, ∃ p ∈ a, p ∈ D := by
  refine ⟨fun ok => ⟨forced_ten ok,trial_needed ok⟩,?_⟩
  rintro ⟨fixed,hit⟩ ids legalI bad
  by_cases h : ∃ p ∈ ten, p ∣ panel ids
  · obtain ⟨p,mem,dvd⟩ := h
    have prime : ∀ p ∈ ten, Nat.Prime p := by decide +kernel
    exact ⟨p,fixed (List.mem_toFinset.mpr mem),prime p mem,dvd⟩
  push Not at h
  obtain ⟨a,ha,dvd⟩ := exception5 _ legalI bad h
  obtain ⟨p,hp,good⟩ := hit a ha
  have valid := (trial_facts a ha).1
  exact ⟨p,good,valid p hp,((PrimeRoutes.named valid (valid _ hp)).mpr hp).trans dvd⟩

set_option maxHeartbeats 3000000 in
theorem hitting : ∀ a ∈ u, ∀ b ∈ v, ∀ c ∈ w, ∃ z ∈ options5, z ⊆ ({a,b,c} : Finset ℕ) := by
  decide +kernel

theorem small (z : Finset ℕ) (mem : z ∈ options5) :
    covers5 (needed ∪ z) ∧ (needed ∪ z).card = 12 := by
  rw [iff_five]
  exact (by decide +kernel : ∀ z ∈ options5,
    (needed ⊆ needed ∪ z ∧ ∀ a ∈ trials, ∃ p ∈ a, p ∈ needed ∪ z) ∧ (needed ∪ z).card = 12) z mem

theorem minimum5 {D : Finset ℕ} (ok : covers5 D) :
    12 ≤ D.card ∧ (D.card = 12 ↔ ∃ z ∈ options5, D = needed ∪ z) := by
  obtain ⟨a,ha,ma⟩ := trial_needed ok u (by simp [trials])
  obtain ⟨b,hb,mb⟩ := trial_needed ok v (by simp [trials])
  obtain ⟨c,hc,mc⟩ := trial_needed ok w (by simp [trials])
  obtain ⟨z,mem,sub⟩ := hitting a ha b hb c hc
  have le : needed ∪ z ⊆ D :=
    Finset.union_subset (forced_ten ok) (sub.trans (Finset.insert_subset ma
        (Finset.insert_subset mb (Finset.singleton_subset_iff.mpr mc))))
  have price := (small z mem).2
  have h := Finset.card_le_card le
  refine ⟨by omega,?_,?_⟩
  · intro e
    exact ⟨z,mem,(Finset.eq_of_subset_of_card_le le (by omega)).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact (small _ hq).2

theorem nine : (options5.map (fun z => needed ∪ z)).toFinset.card = 9 := by decide +kernel

end PrimeWorkshop.FiveColumns

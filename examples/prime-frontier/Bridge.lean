import Slots
import Guard

/-! Link successful Boolean checks to the unrestricted gcd problem.
The searcher need not prove that its finite pool is irredundant. -/
namespace PrimeWorkshop.Frontier.Mask

structure Pool (n : ℕ) (ps : List ℕ) : Prop where
  small : n ≤ 820
  enough : reduction n ps.toFinset
  prime : ∀ j < ps.length, Nat.Prime (atSlot ps j)

variable {ps : List ℕ} {n k data b : ℕ} {s : Bag}

theorem pool_ok (small : n ≤ 820) (test : dominates n ps = true) : Pool n ps := by
  refine ⟨small,domination small test,?_⟩
  simp only [dominates,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at test
  intro j h
  rw [slot_val h]
  exact ((prime_mem _).mp (test.1.2 _ (List.getElem_mem h))).1

theorem complete (pool : Pool n ps) (k : ℕ) : serves n k ps.toFinset := by
  intro I hi diff
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd diff
  obtain ⟨q,mem,pq,sup⟩ := pool.enough p pr
  exact ⟨q,mem,pq,(common ..).mpr fun i h => sup _ (hi.2 i h) ((common ..).mp d i h)⟩

theorem witness (pool : Pool n ps) (sub : s ⊆ Finset.range ps.length) (I : List ℕ) :
    (∃ p ∈ s.image (atSlot ps), Nat.Prime p ∧ p ∣ value n I) ↔
    ¬s ⊆ dead (ps.map (marked n)) I := by
  constructor
  · rintro ⟨p,hp,_,d⟩ allDead
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have low := Finset.mem_range.mp (sub hj)
    exact ((survived pool.small low (pool.prime j low) I).mpr d) (allDead hj)
  intro h
  obtain ⟨j,hj,live⟩ := Finset.not_subset.mp h
  have lo := Finset.mem_range.mp (sub hj)
  exact ⟨_,Finset.mem_image_of_mem _ hj,pool.prime _ lo,
    (survived pool.small lo (pool.prime _ lo) I).mp live⟩

theorem nontriv (pool : Pool n ps) {I : List ℕ} (legal : valid n k I) :
    value n I ≠ 1 ↔ dead (ps.map (marked n)) I ≠ Finset.range ps.length := by
  have actual := complete pool k
  rw [←all_slots,takeSet] at actual
  have w := witness pool (Finset.Subset.refl (Finset.range ps.length)) I
  constructor
  · rintro diff e
    exact w.mp (actual _ legal diff) (by rw [e])
  intro h
  have ne : ¬Finset.range ps.length ⊆ dead (ps.map (marked n)) I := fun sub =>
    h (Finset.Subset.antisymm (by simpa using bounded (ps.map (marked n)) I) sub)
  obtain ⟨p,_,pr,d⟩ := w.mpr ne
  exact fun eq => pr.not_dvd_one (eq ▸ d)

theorem represents (pool : Pool n ps) (rec0 : records n k (ps.map (marked n)) data)
    (hs : s ⊆ Finset.range ps.length) :
    ¬ holds (bad ps.length data) s ↔ serves n k (s.image (atSlot ps)) := by
  rw [bad_iff hs]
  constructor
  · intro ok I hi diff
    apply (witness pool hs I).mpr
    intro sub
    have le := bounded (ps.map (marked n)) I
    exact ok ⟨_,by simpa using le,(rec0 _ le).mpr ⟨_,hi,rfl⟩,(nontriv pool hi).mp diff,sub⟩
  rintro ok ⟨u,le,found,proper,sub⟩
  obtain ⟨I,hi,rfl⟩ := (rec0 u (by simpa using le)).mp found
  exact (witness pool hs I).mp (ok _ hi ((nontriv pool hi).mpr proper)) sub

theorem optimal (pool : Pool n ps) (rec0 : records n k (ps.map (marked n)) data)
    (cost : priced ps.length data b = true) :
    best n k (takeSet ps b) ∧ (takeSet ps b).card = b ∧ b ≤ ps.length := by
  obtain ⟨le,works,minimal⟩ := price_sound cost
  have sub : takeSet ps b ⊆ ps.toFinset := by
    rw [←all_slots]
    exact Finset.image_subset_image (Finset.range_mono le)
  have good : serves n k (takeSet ps b) :=
    (represents pool rec0 (Finset.range_mono le)).mp works
  have lower (E : Bag) (es : E ⊆ ps.toFinset) (ok : serves n k E) : b ≤ E.card := by
    obtain ⟨t,ht,rfl,small⟩ := undo es
    exact (minimal _ ht ((represents pool rec0 ht).mpr ok)).trans small
  have upper : (takeSet ps b).card ≤ b := Finset.card_image_le.trans (Finset.card_range b).le
  exact ⟨unrestricted pool.enough ⟨sub,good,fun E es ok => upper.trans (lower E es ok)⟩,
    le_antisymm upper (lower _ sub good),le⟩

end PrimeWorkshop.Frontier.Mask

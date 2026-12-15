import Cover
import Loss

/-! One additional withdrawal can make every original indispensable.
Each copy has a distinct identity. -/
namespace PrimeWorkshop.Copies
open Loss Cover

inductive RowId where
  | z (i : ℕ)
  | o (i : ℕ)
  | label (p : ℕ)
  deriving DecidableEq
open RowId

def zeros (k : ℕ) := (Finset.range k).image z
def ones (k : ℕ) := (Finset.range k).image o
def pair (k : ℕ) := zeros k ∪ ones k
def team (s : Finset ℕ) (k : ℕ) := pair k ∪ s.image label

def value (s : Finset ℕ) : RowId → ℕ
  | z _ => 0
  | o _ => 1
  | label p => code s {p}

variable {s : Finset ℕ} {k : ℕ} {t : Finset RowId}

theorem zero_size (k : ℕ) : (zeros k).card = k := by
  unfold zeros
  rw [Finset.card_image_of_injective _ (by intro i j eq; simpa using eq),Finset.card_range]

theorem one_size (k : ℕ) : (ones k).card = k := by
  unfold ones
  rw [Finset.card_image_of_injective _ (by intro i j eq; simpa using eq),Finset.card_range]

theorem pair_size (k : ℕ) : (pair k).card = 2*k := by
  have dis : Disjoint (zeros k) (ones k) := by
    rw [Finset.disjoint_left]
    rintro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    simp [ones]
  rw [pair,Finset.card_union_of_disjoint dis,zero_size,one_size,two_mul]

theorem team_size (s : Finset ℕ) (k : ℕ) : (team s k).card = 2*k+s.card := by
  have dis : Disjoint (pair k) (s.image label) := by
    rw [disjoint_comm,Finset.disjoint_left]
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    simp [pair,zeros,ones]
  rw [team,Finset.card_union_of_disjoint dis,pair_size,
      Finset.card_image_of_injective _ (by intro i j eq;simpa using eq)]

theorem parity (h : Labels s) (k : ℕ) :
    against (value s) (team s k) 2 1 = zeros k := by
  ext x
  cases x with
  | z i => simp [against,value,team,pair,zeros,ones]
  | o i => simp [against,value,zeros]
  | label p =>
    have odd : ¬2 ∣ code s {p} := fun d =>
      h.odd (((factor h {p} (by decide : Nat.Prime 2)).mp d).1)
    have eq : code s {p} % 2 = 1 := by omega
    simp [against,value,zeros,eq]

theorem private_test (h : Labels s) {p : ℕ} (hp : p ∈ s) (k : ℕ) :
    against (value s) (team s k) p 0 = insert (label p) (ones k) := by
  ext x
  have prime := h.prime p hp
  cases x with
  | z i => simp [against,value,ones,team,pair,zeros]
  | o i => simp [against,value,ones,team,pair,zeros,Nat.mod_eq_of_lt prime.one_lt]
  | label q =>
    have eq : code s {q} % p = 0 ↔ p ≠ q := by
      rw [← Nat.dvd_iff_mod_eq_zero,factor h _ prime]
      simp [hp]
    simp [against,value,ones,team,pair,zeros,eq]
    grind

/-- With fewer than k withdrawals one zero and one one must remain. -/
theorem enough (s : Finset ℕ) (pos : 0 < k) :
    keeps (value s) (team s k) (pair k) (k-1) := by
  apply (threshold (Finset.subset_union_left ..)).mpr
  intro m hm r
  by_cases zero : 0 % m = r
  · by_cases one : 1 % m = r
    · have eq : m = 1 := by
        by_contra ne
        rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at one
        simp at zero
        omega
      left
      simp [eq] at zero
      simp [against,eq,←zero,Nat.mod_one]
    right
    have sub : ones k ⊆ against (value s) (pair k) m r := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi,?_⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact one
    have size := Finset.card_le_card sub
    rw [one_size] at size
    omega
  right
  have sub : zeros k ⊆ against (value s) (pair k) m r := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi,?_⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact zero
  have size := Finset.card_le_card sub
  rw [zero_size] at size
  omega

theorem cheapest (h : Labels s) (sub : t ⊆ team s k)
    (ok : keeps (value s) (team s k) t (k-1)) : 2*k ≤ t.card := by
  have need := (count sub).mp ok 2 (by decide)
  have zcount := need 1
  rw [parity h,zero_size] at zcount
  have ocount := need 0
  have okeep : ones k ⊆ against (value s) (team s k) 2 0 := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hi),?_⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (by decide : 1 % 2 ≠ 0)
  have oh := Finset.card_le_card okeep
  rw [one_size] at oh
  have separate : Disjoint (against (value s) t 2 1) (against (value s) t 2 0) := by
    simp only [Finset.disjoint_left,against,Finset.mem_filter]
    rintro i ⟨_,n⟩ ⟨_,n'⟩
    omega
  have size := Finset.card_le_card (show
      against (value s) t 2 1 ∪ against (value s) t 2 0 ⊆ t from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint separate] at size
  omega

/-- A further withdrawal forces every copy and every product. -/
theorem all_needed (h : Labels s) (sub : t ⊆ team s k)
    (ok : keeps (value s) (team s k) t k) : t = team s k := by
  have small (m r : ℕ) (pos : 0 < m)
      (low : (against (value s) (team s k) m r).card ≤ k+1) :
      against (value s) (team s k) m r ⊆ t := by
    have size := (count sub).mp ok m pos r
    rw [min_eq_right low] at size
    rw [← Finset.eq_of_subset_of_card_le (fewer _ sub m r) size]
    exact Finset.filter_subset _ _
  have zs := small 2 1 (by decide) (by rw [parity h,zero_size];omega)
  rw [parity h] at zs
  have labels (p : ℕ) (hp : p ∈ s) : insert (label p) (ones k) ⊆ t := by
    have z := small p 0 (h.prime p hp).pos (by
      rw [private_test h hp,Finset.card_insert_of_notMem (by simp [ones]),one_size])
    rwa [private_test h hp] at z
  obtain ⟨q,hq⟩ := h.present
  apply Finset.Subset.antisymm sub
  refine Finset.union_subset (Finset.union_subset zs ?_) ?_
  · exact (Finset.subset_insert _ _).trans (labels q hq)
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  exact labels p hp (Finset.mem_insert_self ..)

/-- The optimum can jump from 2*k to an arbitrarily large value when
the receiver must handle k losses instead of k-1. -/
theorem jump (n k : ℕ) (pos : 0 < k) :
    ∃ s : Finset ℕ, Labels s ∧ n ≤ (team s k).card ∧
      pair k ⊆ team s k ∧ (pair k).card = 2*k ∧ keeps (value s) (team s k) (pair k) (k-1) ∧
      (∀ t ⊆ team s k, keeps (value s) (team s k) t (k-1) → 2*k ≤ t.card) ∧
      (∀ t ⊆ team s k, keeps (value s) (team s k) t k → t = team s k) := by
  obtain ⟨u,hu,card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (n+2)
  let s := u.erase 2
  have size : n < s.card := by
    have h := Finset.card_le_card (show u ⊆ insert 2 s from by
      intro p hp
      by_cases eq : p = 2 <;> simp [s,eq,hp])
    rw [Finset.card_insert_of_notMem (by simp [s])] at h
    omega
  have h : Labels s := ⟨Finset.card_pos.mp (by omega), fun p hp =>
    hu (Finset.mem_erase.mp hp).2,by simp [s]⟩
  exact ⟨s,h,by rw [team_size]; omega,Finset.subset_union_left ..,pair_size k,
    enough s pos,fun _ le ok => cheapest h le ok,fun _ le ok => all_needed h le ok⟩

end PrimeWorkshop.Copies

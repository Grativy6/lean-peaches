import Bands

/-! Partition the eligible columns one prime at a time. Each leaf
represents columns which exclude exactly the same labels. -/
namespace PrimeWorkshop.Frontier.Mask

def finish (j : ℕ) (ys : List ℕ) (i : ℕ) (t : Bag) : Bag :=
  match ys with
  | [] => t
  | y::tail =>
    let u := finish (j+1) tail i t
    if y.testBit i then insert j u else u

def walk (m j : ℕ) (ys : List ℕ) (cols data : ℕ) : ℕ :=
  match ys with
  | [] => if cols == 0 then 0 else data
  | y::tail =>
    if cols == 0 then 0 else
    let hit := cols &&& y
    walk m (j+1) tail (cols ^^^ hit) data |||
      setAt m j (walk m (j+1) tail hit data)

variable {m j : ℕ} {s t : Bag}

theorem fits (j : ℕ) (ys : List ℕ) (i : ℕ) (low : j+ys.length ≤ m)
    (ht : t ⊆ Finset.range m) : finish j ys i t ⊆ Finset.range m := by
  induction ys generalizing j with
  | nil => exact ht
  | cons y ys ih =>
    simp only [List.length_cons] at low
    have h := ih (j+1) (by omega)
    simp only [finish]
    split
    · exact Finset.insert_subset (Finset.mem_range.mpr (by omega)) h
    exact h

theorem prev (hi : j < m) (hs : s ⊆ Finset.range m) (data : ℕ) :
    holds (setAt m j data) s ↔ ∃ u ⊆ Finset.range m, holds data u ∧ insert j u = s := by
  rw [insert_iff hi hs]
  constructor
  · rintro ⟨mem,h|h⟩
    · exact ⟨s,hs,h,Finset.insert_eq_of_mem mem⟩
    exact ⟨s.erase j,(Finset.erase_subset ..).trans hs,h,Finset.insert_erase mem⟩
  rintro ⟨u,_,h,rfl⟩
  refine ⟨Finset.mem_insert_self ..,?_⟩
  by_cases mem : j ∈ u
  · exact .inl (by rwa [Finset.insert_eq_of_mem mem])
  exact .inr (by rwa [Finset.erase_insert mem])

theorem or_iff (a b : ℕ) : holds (a ||| b) s ↔ holds a s ∨ holds b s := by
  simp only [holds,Nat.testBit_or,Bool.or_eq_true]

theorem miss (x y i : ℕ) : (x ^^^ (x &&& y)).testBit i = true ↔
    x.testBit i = true ∧ y.testBit i = false := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem walk_iff (j : ℕ) (ys : List ℕ) (cols data : ℕ)
    (low : j+ys.length ≤ m) (hs : s ⊆ Finset.range m) :
    holds (walk m j ys cols data) s ↔
      ∃ i, cols.testBit i = true ∧ ∃ t ⊆ Finset.range m, holds data t ∧ finish j ys i t = s := by
  induction ys generalizing j cols s with
  | nil =>
    by_cases z : cols = 0
    · simp [walk,z,holds]
    have hit : ∃ i, cols.testBit i = true := by
      by_contra! h
      exact z (Nat.eq_of_testBit_eq fun i => by simpa using h i)
    obtain ⟨i,hi⟩ := hit
    simp only [walk,beq_iff_eq,z,ite_false,finish]
    exact ⟨fun h => ⟨i,hi,s,hs,h,rfl⟩,by rintro ⟨_,_,_,_,h,rfl⟩;exact h⟩
  | cons y ys ih =>
    by_cases z : cols = 0
    · simp [walk,z,holds]
    simp only [List.length_cons] at low
    have lo : j+1+ys.length ≤ m := by omega
    simp only [walk,beq_iff_eq,z,ite_false]
    rw [or_iff,prev (by omega) hs,ih _ _ lo hs]
    constructor
    · rintro (⟨i,h,t,ht,dt,rfl⟩|⟨u,hu,a,rfl⟩)
      · obtain ⟨hc,hy⟩ := (miss ..).mp h
        exact ⟨i,hc,t,ht,dt,by simp [finish,hy]⟩
      obtain ⟨i,h,t,ht,dt,rfl⟩ := (ih _ _ lo hu).mp a
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact ⟨i,h.1,t,ht,dt,by simp [finish,h.2]⟩
    rintro ⟨i,h,t,ht,dt,rfl⟩
    cases hy : y.testBit i with
    | false => exact .inl ⟨i,(miss ..).mpr ⟨h,hy⟩,t,ht,dt,by simp [finish,hy]⟩
    | true =>
      have hu := fits _ _ i lo ht
      exact .inr ⟨_,hu,(ih _ _ lo hu).mpr
        ⟨i,by simp [h,hy],t,ht,dt,rfl⟩,by simp [finish,hy]⟩

end PrimeWorkshop.Frontier.Mask

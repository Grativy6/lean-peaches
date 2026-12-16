import Walk

/-! Exactly which labels can a panel of at most k columns exclude? -/
namespace PrimeWorkshop.Frontier.Mask

def columns (n : ℕ) :=
  let x := (1 <<< n) - 1
  x ^^^ (x &&& 1)

theorem columns_iff (n i : ℕ) : (columns n).testBit i = true ↔ inside n i := by
  rw [columns,miss,oneShift,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,
    ← Bool.not_eq_true,bitOne,inside]
  omega

def dead (ys : List ℕ) : List ℕ → Bag
  | [] => ∅
  | i::I => finish 0 ys i (dead ys I)

def step (n : ℕ) (ys : List ℕ) (data : ℕ) :=
  data ||| walk ys.length 0 ys (columns n) data

def records (n k : ℕ) (ys : List ℕ) (data : ℕ) :=
  ∀ s ⊆ Finset.range ys.length, holds data s ↔ ∃ I, valid n k I ∧ dead ys I = s

theorem bounded (ys I : List ℕ) : dead ys I ⊆ Finset.range ys.length := by
  induction I with
  | nil => exact Finset.empty_subset _
  | cons i I ih => exact fits _ _ i (by simp) ih

theorem initial (n : ℕ) (ys : List ℕ) : records n 0 ys 1 := by
  intro s _
  rw [start]
  constructor
  · rintro rfl
    exact ⟨[],by simp [valid],rfl⟩
  rintro ⟨I,⟨hi,_⟩,rfl⟩
  have : I = [] := by simpa using hi
  rw [this,dead]

theorem advance {n k data : ℕ} {ys : List ℕ} (rec0 : records n k ys data) :
    records n (k+1) ys (step n ys data) := by
  intro s hs
  rw [step,or_iff,rec0 _ hs,walk_iff _ _ _ _ (by simp) hs]
  constructor
  · rintro (⟨I,⟨len,ok⟩,rfl⟩|⟨i,hi,t,ht,hit,rfl⟩)
    · exact ⟨I,⟨by omega,ok⟩,rfl⟩
    obtain ⟨I,⟨len,ok⟩,rfl⟩ := (rec0 _ ht).mp hit
    exact ⟨i::I,⟨by simpa using len,List.forall_mem_cons.mpr
      ⟨(columns_iff ..).mp hi,ok⟩⟩,rfl⟩
  rintro ⟨_|⟨i,I⟩,⟨len,ok⟩,rfl⟩
  · exact .inl ⟨[],by simp [valid],rfl⟩
  obtain ⟨hi,tail⟩ := List.forall_mem_cons.mp ok
  exact .inr ⟨i,(columns_iff ..).mpr hi,_,bounded ys I,
    (rec0 _ (bounded ys I)).mpr ⟨I,⟨by simpa using len,tail⟩,rfl⟩,rfl⟩

end PrimeWorkshop.Frontier.Mask

import RankFormula

namespace ExactCut
open Seven Finset BinarySlices.Ticket

def separates (m d : ℕ) (q : Finset ℕ) :=
  ∀ i j r t, exactLoss (row m i) r d → exactLoss (row m j) t d →
    (∀ x ∈ q, x ∈ r ↔ x ∈ t) → i = j

def swap (m x : ℕ) : Finset ℕ := {1,m,3*m+1,x}

theorem noB {m d : ℕ} (hm : 2 ≤ m) (small : d < 2*m) {i : Model}
    {r : Finset ℕ} (loss : exactLoss (row m i) r d) :
    (m ∉ r ∧ 3*m+1 ∉ r) ↔ i = 1 := by
  obtain ⟨k,fit,rfl⟩ := (lists hm i r).mp loss
  fin_cases i <;> norm_num [a hm,b hm,c hm,visible,indexOf] <;> split_ifs <;> omega

/-- The first obstruction after B is recognized involves just A and C. -/
theorem reduce {m d x : ℕ} (hm : 2 ≤ m) (small : d < 2*m) :
    separates m d (swap m x) ↔
      ∀ s t, s+d ≤ 4*m → t+d ≤ 4*m →
      (∀ y ∈ swap m x, y ∈ atCut m 0 s d ↔ y ∈ atCut m 2 t d) → False := by
  constructor
  · intro ok s t hs ht same
    exact (by decide : (0:Model) ≠ 2) (ok 0 2 _ _ ((lists hm _ _).mpr ⟨s,hs,rfl⟩)
      ((lists hm _ _).mpr ⟨t,ht,rfl⟩) same)
  intro no i j r u hr hu same
  have B : i = 1 ↔ j = 1 := by
    rw [← noB hm small hr,← noB hm small hu,same m (by simp [swap]),
      same (3*m+1) (by simp [swap])]
  have other : i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
    revert B
    exact (by decide : ∀ i j : Model, (i=1 ↔ j=1) → i=j ∨ (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) i j
  obtain ⟨s,hs,rfl⟩ := (lists hm i r).mp hr
  obtain ⟨t,ht,rfl⟩ := (lists hm j u).mp hu
  rcases other with eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  · exact (no s t hs ht same).elim
  exact (no t s ht hs (fun y h => (same y h).symm)).elim

theorem special {m : ℕ} (hm : 2 ≤ m) : separates m (m+1) (swap m (2*m+1)) := by
  rw [reduce hm (by omega)]
  intro s t hs ht same
  have one := same 1 (by simp [swap])
  have mid := same (2*m+1) (by simp [swap])
  have low := same m (by simp [swap])
  simp only [a hm,c hm,visible,indexOf] at one mid low
  split_ifs at * <;> omega

theorem missed {m d x : ℕ} (hm : 2 ≤ m) (small : d < 2*m) (ok : separates m d (swap m x))
    (s t : ℕ) (hs : s+d ≤ 4*m) (ht : t+d ≤ 4*m)
    (first : 1 ∈ atCut m 0 s d ↔ 1 ∈ atCut m 2 t d)
    (lo : m ∈ atCut m 0 s d ↔ m ∈ atCut m 2 t d)
    (hi : 3*m+1 ∈ atCut m 0 s d ↔ 3*m+1 ∈ atCut m 2 t d) :
    ¬(x ∈ atCut m 0 s d ↔ x ∈ atCut m 2 t d) := by
  intro last
  apply (reduce hm small).mp ok s t hs ht
  intro y hy
  simp [swap] at hy
  rcases hy with z|z|z|z <;> subst y <;> assumption

theorem stable {m d : ℕ} (hm : 2 ≤ m) (small : d < 2*m) :
    separates m d (swap m (4*m)) := by
  intro i j r t p q same
  exact enough hm small _ _ _ _ p.1 q.1 (fun x hx => same _ (by simp [swap];simp at hx;tauto))

theorem collapse {m d : ℕ} (hm : 2 ≤ m) (big : 2*m ≤ d) (possible : d ≤ 4*m) :
    ∃ r, exactLoss (row m 1) r d ∧ exactLoss (row m 2) r d := by
  let start := min m (4*m-d)
  have fit : start+d ≤ 4*m := by unfold start; omega
  have eq : atCut m 1 start d = atCut m 2 start d := by
    ext x
    rw [b hm,c hm]
    unfold visible indexOf start
    split_ifs <;> omega
  exact ⟨_,(lists hm 1 _).mpr ⟨start,fit,rfl⟩,(lists hm 2 _).mpr ⟨start,fit,eq⟩⟩
end ExactCut

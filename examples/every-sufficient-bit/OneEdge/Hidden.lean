import OneEdge.Branches

/-! The k observation records are independent of the word. Membership
at the k observers recovers every bit of the word. -/
namespace OneEdge.Branch
open SimpleGraph Finset Role
variable {k : ℕ} (t : ℕ) (s : Bits k)

theorem internalDegree (j : PathIndex k t) (lo : 0 < j.val) (hi : j.val+1 < k+t+4) :
    1 < (net t s).degree (p j) := by
  rw [← card_neighborFinset_eq_degree,one_lt_card]
  refine ⟨p ⟨j.val-1, by omega⟩, ?_, p ⟨j.val+1, hi⟩, ?_, ?_⟩
  · rw [neighbors]; exact Or.inr (Nat.sub_add_cancel lo)
  · rw [neighbors]; exact Or.inl rfl
  · simp only [p, ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega

theorem noLeafNear (i : Fin k) (v : W k t)
    (hv : v ∈ (net t s).neighborFinset (p (root i))) : (net t s).degree v ≠ 1 := by
  rw [neighbors] at hv
  rcases v with j | ⟨l,u⟩
  · simp only [edge,root] at hv
    exact ne_of_gt (internalDegree t s j (by omega) (by omega))
  · change (net t s).degree (arm l u) ≠ 1
    rw [armDegree, (show u = observer from hv.2)]
    exact (by decide : (2 : ℕ) ≠ 1)

theorem membership (i : Fin k) :
    arm i observer ∈ X (net t s) ↔ s i = false := by
  rw [memXhits,minOne]
  have hp : ¬ ∃ u ∈ (net t s).neighborFinset (p (root i)),
      ((net t s).neighborFinset u).card = 1 := by
    rintro ⟨u,hu,he⟩
    rw [card_neighborFinset_eq_degree] at he
    exact noLeafNear t s i u hu he
  have hf : (∃ u ∈ (net t s).neighborFinset (arm i fork),
      ((net t s).neighborFinset u).card = 1) ↔ s i = false := by
    rw [armNeighbors]
    cases he : s i <;>
      simp [armList, or_and_right,exists_or,armDegree,he]
  simp only [qualifying]
  rw [armNeighbors]
  simp only [armList, filter_insert, filter_singleton, hp, hf]
  cases he : s i <;> simp

abbrev blank (k : ℕ) : Bits k := fun _ => false

theorem sub : net t (blank k) ≤ net t s := by
  rintro (j | ⟨i,u⟩) (h | ⟨l,v⟩)
  · exact id
  · exact id
  · exact id
  · cases u <;> cases v <;> simp [net,edge,internal,blank]

/-- A shortest walk from a tip to any observer starts toward its fork. -/
theorem tipDistance (i j : Fin k) (u : Role) (hu : u = tipX ∨ u = tipY) :
    (net t (blank k)).dist (arm i observer) (arm j u) =
    (net t (blank k)).dist (arm i observer) (arm j fork) + 1 := by
  have e : (net t (blank k)).Adj (arm j u) (arm j fork) := by
    rcases hu with rfl | rfl <;> exact ⟨rfl,trivial⟩
  apply le_antisymm (oneStep e _)
  rw [dist_comm (v := arm j fork),dist_comm (v := arm j u)]
  obtain ⟨walk,hw⟩ := (connected t (blank k)).exists_walk_length_eq_dist (arm j u) (arm i observer)
  have ne : arm (t := t) j u ≠ arm i observer := by
    rcases hu with rfl | rfl <;> simp [arm]
  have aux {v : W k t} (q : (net t (blank k)).Walk (arm j u) v)
      (hne : arm j u ≠ v) : (net t (blank k)).dist (arm j fork) v + 1 ≤ q.length := by
    cases q with
    | nil => contradiction
    | cons h pth =>
      rename_i w
      have hh : w ∈ (net t (blank k)).neighborFinset (arm j u) := by
        rw [mem_neighborFinset]; exact h
      rw [armNeighbors] at hh
      have he : w = arm j fork := by
        rcases hu with rfl | rfl <;> simpa [armList,blank] using hh
      subst w
      rw [Walk.length_cons]
      exact Nat.add_le_add_right (dist_le pth) _
  rw [← hw]
  exact aux walk ne

theorem sameRow (i : Fin k) (v : W k t) :
    (net t s).dist (arm i observer) v = (net t (blank k)).dist (arm i observer) v := by
  apply Nat.le_antisymm (((connected t (blank k)) _ _).dist_anti (sub t s))
  refine labelLower (connected t s) _ _ dist_self ?_ v
  intro u w h
  by_cases e : (net t (blank k)).Adj u w
  · exact oneStep e _
  rcases u with a | ⟨j,x⟩ <;> rcases w with b | ⟨l,y⟩
  all_goals try exact (e h).elim
  have hj : j = l := h.1
  subst l
  change (net t (blank k)).dist (arm i observer) (arm j x) ≤
    (net t (blank k)).dist (arm i observer) (arm j y) + 1
  cases x <;> cases y <;> simp [net,edge,internal] at h e
  all_goals simp [tipDistance t i j tipX (Or.inl rfl),tipDistance t i j tipY (Or.inr rfl)]

theorem sameReading (i : Fin k) :
    readAt (net t s) (arm i observer) 1 =
    readAt (net t (blank k)) (arm i observer) 1 := by
  apply Prod.ext
  · exact funext (sameRow t s i)
  · funext v
    simp only [readAt,sameRow]
    split
    next h =>
      have hv : v = arm i observer ∨ v = p (root i) ∨ v = arm i fork := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hz | ho
        · exact Or.inl (((connected t (blank k)).dist_eq_zero_iff.mp hz).symm)
        · have ha : v ∈ (net t (blank k)).neighborFinset (arm i observer) := by
            rw [mem_neighborFinset]; exact dist_eq_one_iff_adj.mp ho
          rw [armNeighbors] at ha
          exact Or.inr (by simpa [armList] using ha)
      rcases hv with rfl | rfl | rfl
      · rw [armNeighbors,armNeighbors]; rfl
      · ext w
        rw [neighbors,neighbors]
        rcases w with j | ⟨l,u⟩ <;> rfl
      · rw [armNeighbors,armNeighbors]; rfl
    next => rfl
end OneEdge.Branch

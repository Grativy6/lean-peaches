import Corners

namespace Ladder
open ExactCut Mixed Seven MissingReply Finset

variable {m g : ℕ} {xs : List ℕ} {r t : Finset ℕ}

/-- If A omits both central positions, its cut cannot reach either
quarter. Hence a C cut agreeing there is strictly inside the quarters. -/
theorem interior (hm : 4 ≤ m)
    (hr : exactLoss (row m 0) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (p : m ∈ r ↔ m ∈ t) (q : 3*m+1 ∈ r ↔ 3*m+1 ∈ t)
    (z : ¬diff r t (2*m)) (w : ¬diff r t (2*m+1)) :
    ∃ u v, r = atCut m 0 u (m+1) ∧ t = atCut m 2 v (m+1) ∧
      m+1 ≤ v ∧ v ≤ 2*m-2 := by
  have size : 2 ≤ m := by omega
  obtain ⟨u,hu,rfl⟩ := (lists size 0 r).mp hr
  obtain ⟨v,hv,rfl⟩ := (lists size 2 t).mp ht
  refine ⟨u,v,rfl,rfl,?_,?_⟩
  · simp only [diff,a size,c size,visible,indexOf] at w p
    split_ifs at w p <;> omega
  simp only [diff,a size,c size,visible,indexOf] at z q
  split_ifs at z q <;> omega

theorem slide (hm : 4 ≤ m) {u v : ℕ} (lo : m+1 ≤ v) (hi : v ≤ 2*m-2)
    (hr : r = atCut m 0 u (m+1)) (ht : t = atCut m 2 v (m+1)) :
    (diff r t v ∧ diff r t (v+1)) ∨
    (diff r t (v+m+1) ∧ diff r t (v+m+2)) ∨
    (diff r t v ∧ diff r t (v+m+2)) := by
  have size : 2 ≤ m := by omega
  have l (x : ℕ) (a₁ : v ≤ x) (a₂ : x ≤ v+1) (a₃ : x ≤ u) : diff r t x := by
    rw [hr,ht]
    simp only [diff,a size,c size,visible,indexOf]
    split_ifs <;> omega
  have h (x : ℕ) (a₁ : v+m+1 ≤ x) (a₂ : x ≤ v+m+2) (a₃ : u+m+2 ≤ x) : diff r t x := by
    rw [hr,ht]
    simp only [diff,a size,c size,visible,indexOf]
    split_ifs <;> omega
  rcases lt_trichotomy u v with lt|eq|gt
  · exact Or.inr (Or.inl ⟨h _ (by omega) (by omega) (by omega),h _ (by omega) (by omega) (by omega)⟩)
  · exact Or.inr (Or.inr ⟨l _ (by omega) (by omega) (by omega),h _ (by omega) (by omega) (by omega)⟩)
  exact Or.inl ⟨l _ (by omega) (by omega) (by omega),l _ (by omega) (by omega) (by omega)⟩

theorem four (ends : covers (endsOnly m) r t) {x y : ℕ} (lo : 1 < x) (lt : x < y)
    (hi : y < 4*m) (dx : diff r t x) (dy : diff r t y)
    (cost : edge m g xs x y) : g ≤ charge (diff r t) xs := by
  have all : charge (fun k => k=1 ∨ k=4*m ∨ k=x ∨ k=y) xs ≤ charge (diff r t) xs := by
    apply mono
    rintro k (a|b|c|d)
    · exact ends _ (Or.inl a)
    · exact ends _ (Or.inr b)
    · rwa [c]
    rwa [d]
  unfold edge at cost
  rw [split_count,split_count,split_count,Mixed.single] at all <;> omega
end Ladder

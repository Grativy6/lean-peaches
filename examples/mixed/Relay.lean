import Spare

/-! A four-unit block can move one of the questions at m to 3m.
The other addresses cover the comparisons that could have lost a vote. -/
namespace Mixed
open Seven Finset ExactCut BinarySlices.Ticket

def rails (m : ℕ) := [1,1,4*m,4*m,2*m,2*m+1,2*m-1,3*m+2]
def rest (m : ℕ) := [3*m,3*m+1,3*m+1,3*m+1,3*m+1] ++ rails m
def relay (m : ℕ) := [m,m,m] ++ rest m

variable {m : ℕ}

theorem edge_test (hm : 5 ≤ m) {i : Model} {r : Finset ℕ}
    (loss : exactLoss (row m i) r (m+1)) : (1 ∉ r ∧ 4*m ∉ r) ↔ i=0 := by
  have size : 2 ≤ m := by omega
  obtain ⟨k,fit,rfl⟩ := (lists size i r).mp loss
  fin_cases i <;> norm_num [a size,b size,c size,visible,indexOf] <;> split_ifs <;> omega

theorem no_bc (hm : 5 ≤ m) {r t : Finset ℕ}
    (hr : exactLoss (row m 1) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (h : ∀ x ∈ rest m, x ∈ r ↔ x ∈ t) : False := by
  have size : 2 ≤ m := by omega
  obtain ⟨u,hu,rfl⟩ := (lists size 1 r).mp hr
  obtain ⟨v,hv,rfl⟩ := (lists size 2 t).mp ht
  have a₁ := h (3*m+1) (by simp [rest])
  have a₂ := h (2*m) (by simp [rest,rails])
  have a₃ := h (2*m-1) (by simp [rest,rails])
  have a₄ := h (3*m) (by simp [rest])
  have a₅ := h (3*m+2) (by simp [rest,rails])
  have vm : v ≥ 2*m-1 := by
    simp only [b size,c size,visible,indexOf] at a₁
    split_ifs at a₁ <;> omega
  have um : u ≤ 2*m-1 := by
    simp only [b size,c size,visible,indexOf] at a₂
    split_ifs at a₂ <;> omega
  have eq : v = 2*m-1 := by
    simp only [b size,c size,visible,indexOf] at a₅
    split_ifs at a₅ <;> omega
  have strict : u < 2*m-1 := by
    simp only [b size,c size,visible,indexOf] at a₃
    split_ifs at a₃ <;> omega
  simp only [b size,c size,visible,indexOf] at a₄
  split_ifs at a₄ <;> omega

theorem one_more (hm : 5 ≤ m) {i j : Model} {r t : Finset ℕ}
    (hr : exactLoss (row m i) r (m+1)) (ht : exactLoss (row m j) t (m+1))
    (ne : i ≠ j) : ∃ x ∈ rest m, ¬(x ∈ r ↔ x ∈ t) := by
  by_contra! no
  have first : i=0 ↔ j=0 := by
    rw [← edge_test hm hr,← edge_test hm ht,no 1 (by simp [rest,rails]),no (4*m) (by simp [rest,rails])]
  have pair : (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) :=
    (by decide : ∀ i j : Model, (i=0 ↔ j=0) → i ≠ j →
      (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) i j first ne
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no_bc hm hr ht no
  exact no_bc hm ht hr (fun x hx => (no x hx).symm)
end Mixed

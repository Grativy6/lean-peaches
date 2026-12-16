import Spare

namespace Mixed
open Finset ExactCut Seven MissingReply

def diff (r t : Finset ℕ) (x : ℕ) := ¬(x ∈ r ↔ x ∈ t)

def covers (p : ℕ → Prop) (r t : Finset ℕ) := ∀ x, p x → diff r t x

def endsOnly (m x : ℕ) := x = 1 ∨ x = 4*m
def centerWith (m y x : ℕ) := x = y ∨ x = 2*m ∨ x = 2*m+1

theorem outer_cases {m : ℕ} (hm : 3 ≤ m) {r t : Finset ℕ}
    (hr : exactLoss (row m 0) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (same : m ∈ r ↔ m ∈ t) (also : 3*m+1 ∈ r ↔ 3*m+1 ∈ t) :
    covers (endsOnly m) r t ∨ covers (centerWith m (4*m)) r t ∨
    covers (centerWith m 1) r t ∨ covers (last m) r t ∨ covers (first m) r t := by
  have size : 2 ≤ m := by omega
  obtain ⟨s,hs,rfl⟩ := (lists size _ _).mp hr
  obtain ⟨u,hu,rfl⟩ := (lists size _ _).mp ht
  by_cases l : 1 ∉ atCut m 2 u (m+1)
  · by_cases z : 2*m ∈ atCut m 0 s (m+1)
    · right;left
      intro x hx
      unfold centerWith at hx
      simp only [diff,a size,c size,visible,indexOf] at l same z ⊢
      split_ifs at * <;> omega
    right;right;right;left
    intro x hx
    unfold last low at hx
    simp only [diff,a size,c size,visible,indexOf] at l same z ⊢
    split_ifs at * <;> omega
  by_cases k : 4*m ∉ atCut m 2 u (m+1)
  · by_cases z : 2*m+1 ∈ atCut m 0 s (m+1)
    · right;right;left
      intro x hx
      unfold centerWith at hx
      simp only [diff,a size,c size,visible,indexOf] at k also z ⊢
      split_ifs at * <;> omega
    right;right;right;right
    intro x hx
    unfold first high at hx
    simp only [diff,a size,c size,visible,indexOf] at k also z ⊢
    split_ifs at * <;> omega
  left
  intro x hx
  unfold endsOnly at hx
  simp only [diff,a size,c size,visible,indexOf] at l k ⊢
  split_ifs at * <;> omega

theorem actual (r t : Finset ℕ) (xs : List ℕ) :
    charge (diff r t) xs = (xs.filter fun x => answer r x != answer t x).length := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [charge,List.filter_cons,ih]
    have eq : (answer r x != answer t x) = true ↔ diff r t x := by
      simp [answer,diff]
    simp only [eq]
    split <;> rfl

theorem flip (r t : Finset ℕ) : diff r t = diff t r := by
  funext x
  exact propext (not_congr (iff_comm))

theorem individual {xs : List ℕ} {r t : Finset ℕ} {x : ℕ} (h : diff r t x) :
    xs.count x ≤ charge (diff r t) xs := by
  rw [← single]
  exact mono (fun _ eq => eq.symm ▸ h) xs

end Mixed

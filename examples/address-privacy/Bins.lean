import Frontier

/- Finite sums of widths. Each choice of the next coordinate has
   a disjoint interval, possibly empty, of exactly the remaining size. -/
namespace Bins

def cut (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cut w i + w i

theorem ordered (w : Nat → Nat) {i j} (p : i≤j) : cut w i ≤ cut w j := by
  induction j with
  | zero =>
    have := Nat.eq_zero_of_le_zero p
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · subst i
      exact Nat.le_refl _
    conv => rhs; rw [cut]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem locate {w : Nat → Nat} {limit z} (h : z < cut w limit) :
    ∃ i, i < limit ∧ cut w i ≤ z ∧ z < cut w i + w i := by
  induction limit with
  | zero => simp [cut] at h
  | succ m ih =>
    rw [cut] at h
    by_cases e : z < cut w m
    · obtain ⟨i,l,a,b⟩ := ih e
      exact ⟨i,by omega,a,b⟩
    exact ⟨m,by omega,by omega,h⟩

theorem separated {w : Nat → Nat} {i j x y}
    (p : x<w i) (q : y<w j) (e : cut w i+x=cut w j+y) :
    i=j ∧ x=y := by
  have same : i=j := by
    by_cases h : i<j
    · have u := ordered w (i:=i+1) (j:=j) h
      rw [cut] at u
      omega
    by_cases r : j<i
    · have u := ordered w (i:=j+1) (j:=i) r
      rw [cut] at u
      omega
    omega
  exact ⟨same,by subst j;omega⟩

def ways (cap : Nat) : Nat → Nat → Nat
  | 0, t => if t=0 then 1 else 0
  | k+1,t => cut (fun i => if i≤t then ways cap k (t-i) else 0) (cap+1)

def width (cap k t i : Nat) := if i≤t then ways cap k (t-i) else 0

theorem next (cap k t : Nat) :
    ways cap (k+1) t = cut (width cap k t) (cap+1) := rfl

end Bins

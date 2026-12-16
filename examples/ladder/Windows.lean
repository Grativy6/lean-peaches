import QuarterPrice

/-! Necessary conditions for a shortest fixed schedule. At scale m the cut
removes exactly m+1 stored entries. A fresh reply can be wrong or blank. -/
namespace Ladder
open ExactCut Mixed MissingReply

def edge (m g : ℕ) (xs : List ℕ) (x y : ℕ) :=
  g ≤ xs.count 1 + xs.count (4*m) + xs.count x + xs.count y

/-- Across each pair of neighboring columns, test two horizontal edges and
one diagonal. Each edge records two places where a competing history can differ. -/
def ladder (m g : ℕ) (xs : List ℕ) :=
  ∀ t, m+1 ≤ t → t ≤ 2*m-2 →
    edge m g xs t (t+1) ∧
    edge m g xs (t+m+1) (t+m+2) ∧
    edge m g xs t (t+m+2)

structure Checks (m g : ℕ) (xs : List ℕ) : Prop where
  length : xs.length = 4*g
  groups : Tight m g xs
  left : charge (low m) xs ≤ xs.count (2*m)
  right : charge (high m) xs ≤ xs.count (2*m+1)
  bl : g ≤ xs.count m + xs.count (2*m-1)
  br : g ≤ xs.count m + xs.count (3*m+2)
  cl : g ≤ xs.count (3*m+1) + xs.count (2*m+2)
  cr : g ≤ xs.count (3*m+1) + xs.count (m-1)
  grid : ladder m g xs

variable {m g e f : ℕ} {xs : List ℕ}

theorem test_edge (hm : 4 ≤ m) (ok : solves m (m+1) xs e f)
    (s t x y : ℕ) (hs : s+(m+1) ≤ 4*m) (ht : t+(m+1) ≤ 4*m)
    (h : 1 < x) (lt : x < y) (up : y < 4*m)
    (only : ∀ z, ¬(z ∈ atCut m 0 s (m+1) ↔ z ∈ atCut m 2 t (m+1)) →
       z=1 ∨ z=4*m ∨ z=x ∨ z=y) : edge m (gap e f) xs x y := by
  have bound := from_pair (by omega) ok 0 (by decide) s t hs ht only
  unfold edge
  rw [split_count,split_count,split_count,single] at bound <;> omega

theorem necessary_grid (hm : 4 ≤ m) (ok : solves m (m+1) xs e f) : ladder m (gap e f) xs := by
  have size : 2 ≤ m := by omega
  intro t lo hi
  constructor
  · apply test_edge hm ok (t+1) t _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    intro z
    simp only [a size,c size,visible,indexOf]
    split_ifs <;> omega
  constructor
  · apply test_edge hm ok (t-1) t _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    intro z
    simp only [a size,c size,visible,indexOf]
    split_ifs <;> omega
  apply test_edge hm ok t t _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  intro z
  simp only [a size,c size,visible,indexOf]
  split_ifs <;> omega

theorem necessary (hm : 4 ≤ m) (ok : solves m (m+1) xs e f)
    (len : xs.length = 4*gap e f) : Checks m (gap e f) xs := by
  have size : 2 ≤ m := by omega
  have t := tight (by omega) ok len
  obtain ⟨l,h⟩ := center_capacity (by omega) ok t
  have p : gap e f ≤ charge (fun x => x = m ∨ x = 2*m-1) xs := by
    apply from_pair size ok 1 (by decide) (2*m-1) (2*m-1) (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have q : gap e f ≤ charge (fun x => x = m ∨ x = 3*m+2) xs := by
    apply from_pair size ok 1 (by decide) (2*m-1) (2*m) (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have r : gap e f ≤ charge (fun x => x = 3*m+1 ∨ x = 2*m+2) xs := by
    apply from_pair size ok 1 (by decide) m m (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have s : gap e f ≤ charge (fun x => x = 3*m+1 ∨ x = m-1) xs := by
    apply from_pair size ok 1 (by decide) m (m-1) (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  rw [split_count,single] at p q r s <;> try omega
  exact ⟨len,t,l,h,p,q,r,s,necessary_grid hm ok⟩
end Ladder

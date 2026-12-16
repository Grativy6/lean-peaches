import Tally

namespace Mixed
open ExactCut Seven MissingReply

structure Tight (m g : ℕ) (xs : List ℕ) : Prop where
  all : charge (used m) xs = xs.length
  ll : xs.count 1 + (xs.count (2*m) + charge (high m) xs) = g
  rr : xs.count (4*m) + (xs.count (2*m+1) + charge (low m) xs) = g
  nn : xs.count m + xs.count (3*m) = g
  ss : xs.count (3*m+1) + xs.count (m+1) = g

variable {m e f : ℕ} {xs : List ℕ}

theorem tight (hm : 3 ≤ m) (ok : solves m (m+1) xs e f)
    (len : xs.length = 4*gap e f) : Tight m (gap e f) xs := by
  have size : 2 ≤ m := by omega
  have l : gap e f ≤ charge (first m) xs := by
    apply from_pair size ok 0 (by decide) (2*m) (3*m-2) (by omega) (by omega)
    intro x
    simp only [a size,c size,first,high,visible,indexOf]
    split_ifs <;> omega
  have r : gap e f ≤ charge (last m) xs := by
    apply from_pair size ok 0 (by decide) (m-1) 1 (by omega) (by omega)
    intro x
    simp only [a size,c size,last,low,visible,indexOf]
    split_ifs <;> omega
  have n : gap e f ≤ charge (north m) xs := by
    apply from_pair size ok 1 (by decide) (2*m-2) (2*m-1) (by omega) (by omega)
    intro x
    simp only [b size,c size,north,visible,indexOf]
    split_ifs <;> omega
  have s : gap e f ≤ charge (south m) xs := by
    apply from_pair size ok 1 (by decide) (m+1) m (by omega) (by omega)
    intro x
    simp only [b size,c size,south,visible,indexOf]
    split_ifs <;> omega
  have U := total hm xs
  have cap := bound (used m) xs
  obtain ⟨u,v,w,z⟩ := unpack hm xs
  constructor <;> omega

theorem center_capacity (hm : 3 ≤ m) (ok : solves m (m+1) xs e f)
    (grp : Tight m (gap e f) xs) :
    charge (low m) xs ≤ xs.count (2*m) ∧ charge (high m) xs ≤ xs.count (2*m+1) := by
  have size : 2 ≤ m := by omega
  have l : gap e f ≤ charge
      (fun x => x = 0 ∨ x = 4*m ∨ x = 2*m ∨ x = 2*m+1) xs := by
    apply from_pair size ok 0 (by decide) 0 1 (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf]
    split_ifs <;> omega
  have r : gap e f ≤ charge
      (fun x => x = 4*m+1 ∨ x = 1 ∨ x = 2*m ∨ x = 2*m+1) xs := by
    apply from_pair size ok 0 (by decide) (3*m-1) (3*m-2) (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf]
    split_ifs <;> omega
  rw [split_count,split_count,split_count,single] at l <;> try omega
  rw [split_count,split_count,split_count,single] at r <;> try omega
  have x0 : xs.count 0 = 0 := absent grp.all (by unfold used first last north south low high;omega)
  have x1 : xs.count (4*m+1) = 0 := absent grp.all (by unfold used first last north south low high;omega)
  have L := grp.ll
  have R := grp.rr
  omega
end Mixed

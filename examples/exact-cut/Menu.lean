import Keys

/-! Ask each numerical question at most once. A design pair differs at
only four integers. The six useful integers suffice whenever that allows. -/
namespace MissingReply

def menu (n : ℕ) : List ℕ :=
  [key n 0, key n 1, key n 2, mate n 0, mate n 1, mate n 2]

def takeCost (n k : ℕ) := (menu n).take ((3*k+1)/2)

theorem no_duplicates {n : ℕ} (pos : 1 ≤ n) : (menu n).Nodup := by
  have h := pair_bounds pos
  simp [menu]
  omega

theorem four_max {n : ℕ} {xs : List ℕ} (fresh : xs.Nodup) (i j : Model) :
    dist (reply n) xs i j ≤ 4 := by
  let pick := fun x => reply n x i != reply n x j
  have h : xs.filter pick ⊆ [key n i,mate n i,key n j,mate n j] := by
    intro x hx
    exact four_positions (bne_iff_ne.mp (List.mem_filter.mp hx).2)
  exact (fresh.filter pick).length_le_of_subset h

theorem fresh_limit {n e f : ℕ} {xs : List ℕ} (fresh : xs.Nodup)
    (fit : fits (reply n) xs (start f) e) : gap e f ≤ 4 :=
  ((three_pairs _ _ _ _).mp fit).1.trans (four_max fresh 0 1)

theorem available_length (n e f : ℕ) (cap : gap e f ≤ 4) :
    (takeCost n (gap e f)).length = fixedCost e f := by
  simp [takeCost,menu,fixedCost]
  omega

theorem sufficient {n : ℕ} (pos : 1 ≤ n) (e f : ℕ) (cap : gap e f ≤ 4) :
    fits (reply n) (takeCost n (gap e f)) (start f) e := by
  have lo := low_targets pos
  have hi := high_targets pos
  unfold targets at lo hi
  rw [three_pairs]
  have one : 0 < gap e f := by unfold gap; omega
  generalize gap e f = k at *
  interval_cases k <;>
    norm_num [dist,takeCost,menu,lo,hi]

theorem full_menu {n : ℕ} (pos : 1 ≤ n) (e f : ℕ) :
    fits (reply n) (menu n) (start f) e ↔ gap e f ≤ 4 := by
  refine ⟨fresh_limit (no_duplicates pos),?_⟩
  intro h
  have lo := low_targets pos
  have hi := high_targets pos
  unfold targets at lo hi
  rw [three_pairs]
  norm_num [dist,menu,lo,hi]
  exact h

end MissingReply

import Board

namespace SixQuestions
set_option maxRecDepth 11000
set_option maxHeartbeats 12000000

def firsts := here board (1,6)
def branchAt (tile : Block) := (patterns 8 (remove board tile)).map (tile :: ·)
def branch (i : Nat) := branchAt (firsts.getD i [])
def jam (g : Pattern) := blocked 2 g axis

-- Split the computation at the first rectangle. Each call is kernel reduced.
theorem case0 : (branch 0).length = 5 ∧ (branch 0).all jam = true := by decide +kernel
theorem case1 : (branch 1).length = 22 ∧ (branch 1).all jam = true := by decide +kernel
theorem case2 : (branch 2).length = 22 ∧ (branch 2).all jam = true := by decide +kernel
theorem case3 : (branch 3).length = 5 ∧ (branch 3).all jam = true := by decide +kernel
theorem case4 : (branch 4).length = 0 ∧ (branch 4).all jam = true := by decide +kernel
theorem case5 : (branch 5).length = 0 ∧ (branch 5).all jam = true := by decide +kernel
theorem case6 : (branch 6).length = 0 ∧ (branch 6).all jam = true := by decide +kernel
theorem case7 : (branch 7).length = 10 ∧ (branch 7).all jam = true := by decide +kernel
theorem case8 : (branch 8).length = 0 ∧ (branch 8).all jam = true := by decide +kernel
theorem case9 : (branch 9).length = 0 ∧ (branch 9).all jam = true := by decide +kernel
theorem case10 : (branch 10).length = 0 ∧ (branch 10).all jam = true := by decide +kernel

theorem firstCount : firsts.length = 11 := by decide
theorem allBranches (i : Nat) (hi : i < firsts.length) :
    (branch i).all jam = true := by
  rw [firstCount] at hi
  have mem : i ∈ [0,1,2,3,4,5,6,7,8,9,10] := List.mem_range.mpr hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0.2
  · exact case1.2
  · exact case2.2
  · exact case3.2
  · exact case4.2
  · exact case5.2
  · exact case6.2
  · exact case7.2
  · exact case8.2
  · exact case9.2
  · exact case10.2

theorem covered (g : Pattern) (ok : g ∈ patterns 9 board) : blocked 2 g axis = true := by
  change g ∈ firsts.flatMap branchAt at ok
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp ok
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hr
  have e : firsts.getD i [] = firsts[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  exact List.all_eq_true.mp (allBranches i h) _ (by unfold branch;rw [e]; exact m)

end SixQuestions

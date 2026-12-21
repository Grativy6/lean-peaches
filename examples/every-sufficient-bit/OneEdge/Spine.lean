import OneEdge.Rows
import OneEdge.Geometry

/-! Distances in the graph with the edge removed. Each cell hangs from a
single site, so its depth contributes equally to both endpoint distances. -/
namespace OneEdge
open SimpleGraph Kind Spacer
variable {r : ℕ}

def depth : Kind → ℕ
  | S => 0
  | h => 1
  | x | y => 2
  | a | b => 3
  | L | M | R | T => 4

def base (r : ℕ) (back : Bool) : V r :=
  if back then c (last r) S else z z3

def axis (r : ℕ) (back : Bool) (j : ℕ) : ℕ :=
  if back then 3*r+3-j else j

def height (back : Bool) : V r → ℕ
  | .inl z3 => axis r back 0
  | .inl z2 => axis r back 1
  | .inl z1 => axis r back 2
  | .inr (i,k) => axis r back (i.val+3) + depth k

theorem heightStep (back : Bool) (v w : V r) (e : (graph r false).Adj v w) :
    height back v ≤ height back w + 1 := by
  rw [adj] at e
  rcases v with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp only [nbr,left,right] at e
  all_goals try split_ifs at e
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  all_goals rcases e with rfl | rfl | rfl
  all_goals simp [height,depth,up,down,axis,-Fin.val_eq_zero_iff]
  all_goals try split_ifs
  all_goals try omega
  all_goals grind

theorem heightDown (back : Bool) (v : V r) (hne : v ≠ base r back) :
    ∃ w, (graph r false).Adj v w ∧ height back w < height back v := by
  rcases v with u | ⟨i,k⟩
  · cases u <;> cases back <;>
      simp [adj, nbr, z, c, base, height, axis, depth, or_and_right, exists_or] at *
  cases k
  case S =>
    cases back
    · refine ⟨left i, ?_, ?_⟩
      · rw [adj]; simp only [c,nbr]; split <;> simp
      · have hz : (0 : I r).val = 0 := rfl
        simp only [left]; split_ifs <;> simp [height,depth,axis,down,-Fin.val_eq_zero_iff]
        omega
    · have hi : i.val ≠ 3*r := by
        simpa [base,c,last,Fin.ext_iff] using hne
      refine ⟨right i, ?_, ?_⟩
      · simp [adj,c,nbr,hi]
      · simp [right,hi,c,height,depth,axis,up]
        omega
  all_goals simp [adj,nbr,c,height,depth,or_and_right,exists_or]

theorem endpointDistance (back : Bool) (v : V r) :
    (graph r false).dist v (base r back) = height back v := by
  rw [dist_comm]
  refine labelExact (connected r false) _ _ ?_ (heightStep back) (heightDown back) _
  cases back <;> simp [base, height, axis, z, c, last, depth]

theorem leftDistance (i : I r) (k : Kind) :
    (graph r false).dist (c i k) (z z3) = i.val + 3 + depth k :=
  endpointDistance false (c i k)

theorem rightDistance (i : I r) (k : Kind) :
    (graph r false).dist (c i k) (c (last r) S) = 3*r - i.val + depth k := by
  simpa [base, height, c, axis] using endpointDistance true (c i k)

/-- Exact test for every vertex of every cell, of either parity. -/
theorem cellRowIff (i : I r) (k : Kind) :
    (∀ w, (graph r true).dist (c i k) w = (graph r false).dist (c i k) w) ↔
      (2*i.val + 2 ≤ 3*r ∧ 3*r ≤ 2*i.val + 4) := by
  rw [rowIff (link r) (cut r) (connected r false), leftDistance, rightDistance]
  omega
end OneEdge

import EndPrice

namespace Ladder
open ExactCut Mixed MissingReply

def strip (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (a+2*n) :: strip a n

theorem strip_length (a n : ℕ) : (strip a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [strip,List.length_cons,ih]

theorem in_strip (a n x : ℕ) :
    x ∈ strip a n ↔ ∃ j, j < n ∧ x=a+2*j := by
  induction n with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip,List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨n,by omega,h⟩
      exact ⟨j,by omega,e⟩
    rintro ⟨j,h,e⟩
    rcases (by omega : j=n ∨ j<n) with rfl|lt
    · exact Or.inl e
    exact Or.inr ⟨j,lt,e⟩

def side (m n : ℕ) := strip (m+2) n ++ strip (2*m+3) n
def heavy (m n : ℕ) :=
  List.replicate (2*m-5) m ++ List.replicate (2*m-5) (3*m+1) ++
  List.replicate (m-3) 1 ++ List.replicate (m-3) (4*m) ++
  List.replicate n (2*m) ++ List.replicate n (2*m+1)
def pattern (m n : ℕ) := heavy m n ++ side m n

variable {m n : ℕ}

theorem side_slots (even : m=2*n+2) {x : ℕ} (mem : x ∈ side m n) :
    (m+2 ≤ x ∧ x < 2*m) ∨ (2*m+2 ≤ x ∧ x < 3*m) := by
  simp only [side,List.mem_append,in_strip] at mem
  rcases mem with ⟨j,lt,e⟩ | ⟨j,lt,e⟩ <;> omega

theorem heavy_slots (hm : 4 ≤ m) {x : ℕ} (mem : x ∈ heavy m n) :
    core m x := by
  simp [heavy] at mem
  unfold core;omega

theorem core_count (even : m=2*n+2) {x : ℕ} (h : core m x) :
    (pattern m n).count x = (heavy m n).count x := by
  have z : x ∉ side m n := by
    intro mem
    have := side_slots even mem
    unfold core at h
    omega
  rw [pattern,List.count_append,List.count_eq_zero.mpr z,Nat.add_zero]

theorem heavy_counts (hm : 4 ≤ m) (even : m=2*n+2) :
    let xs := pattern m n
    xs.count 1 = m-3 ∧ xs.count (4*m) = m-3 ∧
    xs.count m = 2*m-5 ∧ xs.count (3*m+1) = 2*m-5 ∧
    xs.count (2*m) = n ∧ xs.count (2*m+1) = n := by
  dsimp only
  rw [core_count even (x:=1) (by unfold core;tauto),
    core_count even (x:=4*m) (by unfold core;tauto),
    core_count even (x:=m) (by unfold core;tauto),
    core_count even (x:=3*m+1) (by unfold core;tauto),
    core_count even (x:=2*m) (by unfold core;tauto),
    core_count even (x:=2*m+1) (by unfold core;tauto)]
  simp (disch := omega) [heavy,List.count_replicate,ite_eq_right]
end Ladder

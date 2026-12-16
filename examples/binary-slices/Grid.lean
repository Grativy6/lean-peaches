import Mathlib.Data.List.Pairwise

/-! The same three-mask question on m equal cells. In the middle branch
the continuous bound can require a fraction of a cell. -/
namespace SharedSlices.Grid

structure Parts where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ

def apart (d u v : ℕ) := u+d ≤ v ∨ v+d ≤ u

def works (p : Parts) (m o d : ℕ) : Prop :=
  p.a ≤ p.b ∧ p.b ≤ p.c ∧ p.x+p.y+p.z+p.t = o ∧ p.a+p.b+p.c+o ≤ m ∧
  [0,p.a,p.b,p.c,p.a+p.b+p.x,p.a+p.c+p.y,p.b+p.c+p.z].Pairwise (apart d)

def fits (m o d : ℕ) : Prop :=
  6*d+o ≤ m ∧ (7*d+o ≤ m ∨ 9*d < m ∨ (9*d = m ∧ 3 ∣ o))

theorem upper (p : Parts) {m o d : ℕ} (h : works p m o d) : fits m o d := by
  simp [works,List.pairwise_cons] at h
  obtain ⟨a,b,t,size,⟨oa,_⟩,⟨ab,_⟩,⟨bc,_⟩,⟨cd,_⟩,⟨de,df⟩,ef⟩ := h
  unfold apart at oa ab bc cd de df ef
  have priv : d ≤ p.a ∧ p.a+d ≤ p.b ∧ p.b+d ≤ p.c := by omega
  refine ⟨by omega,?_⟩
  rcases cd with before|after
  · have high : 3*p.c+6*d ≤
        (p.a+p.b+p.x)+(p.a+p.c+p.y)+(p.b+p.c+p.z) := by omega
    have nine : 9*d ≤ m := by omega
    by_cases more : 9*d < m
    · exact Or.inr (Or.inl more)
    have eq : p.a+p.b+p.c+o = m ∧ p.a+d = p.b ∧ p.b+d = p.c := by omega
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  exact Or.inl (by omega)

theorem lower {m o d : ℕ} (h : fits m o d) : ∃ p, works p m o d := by
  unfold fits at h
  by_cases small : 7*d+o ≤ m
  · refine ⟨⟨d,2*d,4*d,0,0,0,o⟩,?_⟩
    simp [works,apart,List.pairwise_cons]
    repeat' first | apply And.intro | omega
  by_cases high : 3*d ≤ o
  · refine ⟨⟨d,2*d,3*d,d,d,d,o-3*d⟩,?_⟩
    simp [works,apart,List.pairwise_cons]
    repeat' first | apply And.intro | omega
  let r := o / 3
  by_cases two : o % 3 = 2
  · refine ⟨⟨2*d-r-1,3*d-r,4*d-r,r+1,r+1,r,0⟩,?_⟩
    simp [works,apart,List.pairwise_cons,r]
    repeat' first | apply And.intro | omega
  refine ⟨⟨2*d-r,3*d-r,4*d-r,r,r,r,o%3⟩,?_⟩
  simp [works,apart,List.pairwise_cons,r]
  repeat' first | apply And.intro | omega

theorem criterion (m o d : ℕ) : (∃ p, works p m o d) ↔ fits m o d :=
  ⟨fun ⟨p,h⟩ => upper p h, lower⟩

theorem eighteen : (∃ p, works p 18 5 1) ∧ ¬∃ p, works p 18 5 2 := by
  rw [criterion,criterion]
  unfold fits
  omega

#print axioms criterion
#print axioms eighteen
end SharedSlices.Grid

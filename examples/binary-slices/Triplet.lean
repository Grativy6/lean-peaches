import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Three masks with one normalized union reading. Sort the three
private masses. The data include exactly three pair-only parts,
the triple intersection, and possibly unused space. -/
namespace SharedSlices

structure Masks where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ
  abc : ℝ

namespace Masks

noncomputable def overlap (m : Masks) := m.ab + m.ac + m.bc + m.abc
noncomputable def used (m : Masks) := m.a + m.b + m.c + m.overlap

def valid (m : Masks) (o : ℝ) : Prop :=
  0 ≤ m.a ∧ m.a ≤ m.b ∧ m.b ≤ m.c ∧ 0 ≤ m.ab ∧ 0 ≤ m.ac ∧ 0 ≤ m.bc ∧
  0 ≤ m.abc ∧ m.overlap = o ∧ m.used ≤ 1

/-- Subtract each nonempty union from the mass used. Index it by the
visits left out. The empty high set is already known from the peak. -/
noncomputable def levels (m : Masks) : List ℝ :=
  [0,m.a,m.b,m.c,m.a+m.b+m.ab,m.a+m.c+m.ac,m.b+m.c+m.bc]

def apart (d u v : ℝ) : Prop := u+d ≤ v ∨ v+d ≤ u

def resolves (m : Masks) (d : ℝ) := m.levels.Pairwise (apart d)

theorem reflect (d t u v : ℝ) : apart d (t-u) (t-v) ↔ apart d u v := by
  unfold apart
  constructor <;> rintro (h|h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem ordered {d u v : ℝ} (h : apart d u v) (le : u ≤ v) : u+d ≤ v := by
  rcases h with a|a <;> linarith

theorem three_above {c d u v w : ℝ}
    (p : c+d ≤ u) (q : c+d ≤ v) (r : c+d ≤ w)
    (uv : apart d u v) (uw : apart d u w) (vw : apart d v w) :
    3*c + 6*d ≤ u+v+w := by
  rcases uv with h|h <;> rcases uw with j|j <;> rcases vw with k|k <;> linarith

/-- The largest private part either comes after the first pair or
before all three pairs. Dividing the possibilities here gives the bend. -/
theorem limit {m : Masks} {o d : ℝ} (ok : m.valid o) (spaced : m.resolves d) :
    6*d + o ≤ 1 ∧ (7*d + o ≤ 1 ∨ 9*d ≤ 1) := by
  obtain ⟨a,b,c,x,y,z,t,h,size⟩ := ok
  simp [resolves,levels,List.pairwise_cons] at spaced
  obtain ⟨⟨oa,_⟩,⟨ab,_⟩,⟨bc,_⟩,⟨cd,_⟩,⟨de,df⟩,ef⟩ := spaced
  have one := ordered oa a
  have two := ordered ab b
  have three := ordered bc c
  unfold used at size
  rw [h] at size
  refine ⟨by linarith,?_⟩
  rcases cd with low|high
  · right
    have sum := three_above low (by linarith) (by linarith) de df ef
    unfold overlap at h
    linarith
  left
  linarith

#print axioms reflect
#print axioms limit
end Masks
end SharedSlices

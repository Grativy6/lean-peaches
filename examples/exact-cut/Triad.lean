import Mathlib.Tactic.FinCases

/-! Scores for two addresses. Both missing numbers of the true design
always answer no. One address in a different pair may also answer no.
A blank does not change either score. -/
namespace OneLoss

structure Pair where
  lo : ℤ
  hi : ℤ
  no : ℤ
  side : Bool
  deriving DecidableEq, Repr

def empty : Pair := ⟨0,0,0,false⟩

def Pair.ok (p : Pair) : Prop :=
  p.lo ≤ p.hi ∧ 0 ≤ p.hi ∧ 0 ≤ p.no ∧ p.lo+p.hi ≤ p.no ∧ 2*p.hi ≤ p.no+1

def Pair.ticks (p : Pair) : ℤ := 2*p.no-p.lo-p.hi
def Pair.atSide (p : Pair) (u : Bool) := if u=p.side then p.lo else p.hi

def Pair.enter (p : Pair) (ans : Bool) : Pair :=
  if ans then ⟨p.lo-1,p.hi,p.no,p.side⟩
  else if p.lo < p.hi then ⟨p.lo+1,p.hi,p.no+1,p.side⟩
  else ⟨p.hi,p.hi+1,p.no+1,!p.side⟩

variable {p x y z : Pair}

theorem Pair.next (h : p.ok) (ans : Bool) :
    (p.enter ans).ok ∧ (p.enter ans).ticks = p.ticks+1 ∧
    (p.enter ans).no = p.no+(if ans then 0 else 1) ∧
    (p.enter ans).lo+(p.enter ans).hi =
      p.lo+p.hi+(if ans then -1 else 1) := by
  unfold ok at h
  cases ans <;> simp only [ok,enter,ticks] <;> split_ifs <;> simp <;> omega

theorem Pair.record (h : p.ok) (ans u : Bool) :
    (p.enter ans).atSide u = p.atSide u +
      if u = p.side then (if ans then -1 else 1) else 0 := by
  obtain ⟨a,b,n,s⟩ := p
  have ord : a ≤ b := h.1
  by_cases lt : a < b <;> cases s <;> cases u <;> cases ans <;>
    simp [atSide,enter,lt] <;> omega

/-- Compare the smaller tallies first. Break a tie using the larger one. -/
def before (p q : Pair) := p.lo < q.lo ∨ p.lo = q.lo ∧ p.hi ≤ q.hi

/-- Only the first two pairs are constrained numerically. -/
def ready (x y z : Pair) : Prop :=
  before x y ∧ before y z ∧ y.lo ≤ x.lo+1 ∧ (x.lo < y.lo → y.hi ≤ x.hi)

theorem reinsert (a : ready x y z) (b : z.ok) (ans : Bool) :
    ready x y (z.enter ans) ∨ ready x (z.enter ans) y ∨ ready (z.enter ans) x y := by
  have one : z.lo-1 ≤ (z.enter ans).lo := by
    unfold Pair.ok at b
    unfold Pair.enter
    split_ifs <;> simp <;> omega
  have two : z.hi ≤ (z.enter ans).hi := by
    unfold Pair.enter
    split_ifs <;> simp; omega
  unfold ready before at *
  omega

/-- A candidate at p can explain at most the greater of the other
two high tallies by spending its one prior deletion. -/
def floorCost (total : ℤ) (p q r : Pair) : ℤ :=
  total - (p.lo+p.hi) - max q.hi r.hi

theorem last_two (a : ready x y z) (b : x.ok) (c : y.ok) (g : z.ok)
    (f : ℤ) (budget : 3*f+3 ≤ x.ticks+y.ticks+z.ticks) :
    let n := x.no+y.no+z.no
    ¬((floorCost n x y z ≤ f ∧ floorCost n y x z ≤ f) ∨
      (floorCost n x y z ≤ f ∧ floorCost n z x y ≤ f) ∨
      (floorCost n y x z ≤ f ∧ floorCost n z x y ≤ f)) := by
  simp only [floorCost, max_def]
  unfold ready before at a
  unfold Pair.ok at b c g
  unfold Pair.ticks at budget
  split_ifs <;> omega

#print axioms reinsert
#print axioms last_two
end OneLoss

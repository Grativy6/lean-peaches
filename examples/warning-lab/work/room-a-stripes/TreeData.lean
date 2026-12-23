import Jets

namespace Stripes.Tree

/-- A leaf carries a cutoff, common order, binary polynomial code,
    final depth, and the residue occupied by an old simple root (if any). -/
inductive Cover where
  | leaf (c v code H x : ℕ)
  | fork (left right : Cover)

def extra (code : ℕ) : ℕ := if code=0 then 0 else 1
def early (a c : ℕ) : ℕ := if a ≤ c then 1 else 0

def accept (k a d c v code H x : ℕ) : Bool :=
  decide (0 < d ∧ d ≤ v ∧ d ≤ H ∧ k < 2^H ∧ c ≤ k ∧ a < 2^d ∧ c < a+2^d) &&
  decide (v+H+(if code=0 then 0 else H-d) ≤ totalCost a d c+c) &&
  checkJet k a d c v code &&
  (code==0 || (decide (x<2^H ∧ x%2^d=a ∧ (x≤c ∨ k<x)) &&
    decide ((2:ℤ)^(v+(H-d)) ∣ (low k x 0 c).a)))

def valid (k a d : ℕ) : Cover → Bool
  | .leaf c v code H x => accept k a d c v code H x
  | .fork p q => valid k a (d+1) p && valid k (a+2^d) (d+1) q

def tally (a d : ℕ) : Cover → ℕ × ℕ
  | .leaf c _ code _ _ => (extra code,early a c)
  | .fork p q =>
    let x := tally a (d+1) p
    let y := tally (a+2^d) (d+1) q
    (x.1+y.1,x.2+y.2)

theorem join {k a d : ℕ} {p q : Cover} (left : valid k a (d+1) p)
    (right : valid k (a+2^d) (d+1) q) : valid k a d (.fork p q) := by
  rw [valid,left,right];rfl

end Stripes.Tree

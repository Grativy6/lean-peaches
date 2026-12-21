import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One edge · the two graphs
Christopher D. Pang with Hearthline (OpenAI Codex), December 2026.

Zero-based cell indices. Each cell is a site S and a copy of K₃,₃ with
one edge subdivided three times. The three spacers are separate vertices.
The only switch is z₃ — S(last). The nine-vertex block is prior work.
-/

namespace OneEdge
open SimpleGraph Finset

inductive Spacer | z1 | z2 | z3 deriving DecidableEq
inductive Kind | S | a | b | x | h | y | L | M | R | T deriving DecidableEq
open Kind Spacer
instance : Fintype Spacer := ⟨{z1,z2,z3}, by intro k; cases k <;> simp⟩
instance : Fintype Kind := ⟨{S,a,b,x,h,y,L,M,R,T}, by intro k; cases k <;> simp⟩
abbrev I (r : ℕ) := Fin (3*r+1)
abbrev V (r : ℕ) := Spacer ⊕ (I r × Kind)
variable {r : ℕ}

abbrev z (u : Spacer) : V r := .inl u
abbrev c (i : I r) (k : Kind) : V r := .inr (i,k)
abbrev last (r : ℕ) : I r := Fin.last (3*r)
def down (i : I r) : I r := ⟨i.val - 1, by omega⟩
def up (i : I r) : I r := ⟨min (i.val+1) (3*r), by omega⟩

def left (i : I r) : V r := if i.val = 0 then z z1 else c (down i) S
def right (i : I r) : V r := if i.val = 3*r then z z3 else c (up i) S

/-- List each neighbour once. The flag is true in the closed graph. -/
def nbr (on : Bool) : V r → List (V r)
  | .inl z1 => [z z2, c 0 S]
  | .inl z2 => [z z1, z z3]
  | .inl z3 => if on then [z z2, c (last r) S] else [z z2]
  | .inr (i,S) => if i.val = 3*r ∧ on = false then [c i h, left i]
                  else [c i h, left i, right i]
  | .inr (i,a) => [c i x, c i R, c i T]
  | .inr (i,b) => [c i y, c i L, c i M]
  | .inr (i,x) => [c i a, c i h]
  | .inr (i,h) => [c i x, c i y, c i S]
  | .inr (i,y) => [c i b, c i h]
  | .inr (i,L) | .inr (i,M) => [c i b, c i R, c i T]
  | .inr (i,R) | .inr (i,T) => [c i a, c i L, c i M]

theorem clean (on : Bool) (v : V r) : (v :: nbr on v).Nodup := by
  have hzero : (0 : I r).val = 0 := rfl
  rcases v with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp [nbr, z, c, left, right, up, down]
  all_goals try split_ifs
  all_goals try simp [Fin.ext_iff, -Fin.val_eq_zero_iff]
  all_goals omega

set_option maxHeartbeats 1600000 in
theorem reverse (on : Bool) (u v : V r) : v ∈ nbr on u → u ∈ nbr on v := by
  have hzero : (0 : I r).val = 0 := rfl
  rcases u with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp only [nbr, left, right]
  all_goals try split_ifs
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]
  all_goals
    intro hv
    rcases hv with rfl | rfl | rfl
  all_goals simp [z, c, up, down, last, Fin.ext_iff, -Fin.val_eq_zero_iff]
  all_goals try split_ifs
  all_goals try simp [Fin.ext_iff, -Fin.val_eq_zero_iff]
  all_goals first | omega | grind

def graph (r : ℕ) (on : Bool) : SimpleGraph (V r) where
  Adj u v := v ∈ nbr on u
  symm := ⟨reverse on⟩
  loopless := ⟨fun v => (List.nodup_cons.mp (clean on v)).1⟩

noncomputable instance (r : ℕ) (on : Bool) : DecidableRel (graph r on).Adj :=
  fun _ _ => Classical.propDecidable _

theorem adj (on : Bool) (u v : V r) : (graph r on).Adj u v ↔ v ∈ nbr on u := Iff.rfl

theorem neighbors (on : Bool) (v : V r) :
    (graph r on).neighborFinset v = (nbr on v).toFinset := by
  ext w
  rw [mem_neighborFinset, adj, List.mem_toFinset]

theorem deg (on : Bool) (v : V r) : (graph r on).degree v = (nbr on v).length := by
  rw [degree, neighbors, List.toFinset_card_of_nodup (clean on v).of_cons]

theorem order (r : ℕ) : Fintype.card (V r) = 10*(3*r+1)+3 := by
  have hz : Fintype.card Spacer = 3 := by decide
  have hk : Fintype.card Kind = 10 := by decide
  simp [V, I, Fintype.card_prod, Fintype.card_sum, hz, hk]
  omega
end OneEdge

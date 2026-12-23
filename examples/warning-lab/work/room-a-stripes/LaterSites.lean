import FirstDivision
import OrdinaryWords

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Lifted

/-- Six sites per length. At length 40 the first two sites are
    handled by the initial grid, so the new list starts at i=2. -/
def baseAt (i : ℕ) := if i%6 < 2 then 138 else if i%6 < 4 then 394 else 650
def lengthAt (i : ℕ) := 40+i/6
def parityAt (i : ℕ) := i%2
def addressAt (i : ℕ) := headAt (baseAt i) (lengthAt i)
def firstWord (i : ℕ) := start (baseAt i) (parityAt i)
def orderAt (i : ℕ) := Lifted.rate (baseAt i) (parityAt i)

theorem site (i : ℕ) : Lifted.Prefix (addressAt i) (baseAt i) (lengthAt i) := by
  refine ⟨by unfold lengthAt;omega,?_,rfl⟩
  unfold baseAt
  split_ifs <;> omega

theorem bit (i : ℕ) : parityAt i < 2 := Nat.mod_lt _ (by decide)

theorem identifies (len : lengthAt i=lengthAt j) (base : baseAt i=baseAt j)
    (same : parityAt i=parityAt j) : i=j := by
  unfold lengthAt at len
  unfold parityAt at same
  unfold baseAt at base
  split_ifs at base <;> omega

structure Data (i : ℕ) where
  C : ℕ
  D : ℕ
  W : ℕ
  x : ℕ
  row : Lifted.Row (addressAt i) (firstWord i) (orderAt i) x C D W

theorem supply (i : ℕ) : Nonempty (Data i) := by
  obtain ⟨C,D,W,x,w⟩ := ((site i).window (bit i)).classify
  exact ⟨⟨C,D,W,x,w⟩⟩

def dataAt (i : ℕ) := Classical.choice (supply i)

def price (i : ℕ) := (dataAt i).W+2

def earns (i k : ℕ) :=
  let t := dataAt i
  k%2^t.W=t.x%2^t.W ∧ ¬sent t.x t.C t.D t.W k (orderAt i)

def occurs (k : ℕ) := ∃ i ≥ 2, earns i k

theorem cost_bound (i : ℕ) :
    14 ≤ (dataAt i).D ∧ 25 ≤ (dataAt i).W ∧ addressAt i ≤ 2*(dataAt i).W := by
  have := (dataAt i).row.toChoice.prices
  have := (dataAt i).row.toChoice.large
  have := (dataAt i).row.data.low
  omega

theorem specific (h : earns i k) :
    Seed k (addressAt i) (dataAt i).D ∧ loss (cleared k) (addressAt i) (dataAt i).D=2 ∧
    k%2^19=firstWord i ∧ k%2=parityAt i ∧ (places k).card+2 ≤ k := by
  obtain ⟨low,away⟩ := h
  have row := (dataAt i).row
  have c := row.toChoice.copy low
  have tag := (site i).info (bit i)
  have same := parity_of_mod (by decide : 1 ≤ 19)
    (c.same.trans (Nat.mod_eq_of_lt tag.2.1).symm)
  exact ⟨c.hit,((row.rule low).1.trans (ite_eq_right away)),c.same,
    same.trans tag.2.2.1,row.missing low away⟩

theorem only_one (left : earns i k) (right : earns j k) : i=j := by
  obtain ⟨base,len,_⟩ := (site i).one_place (site j) (specific left).1 (specific right).1
  exact identifies len base ((specific left).2.2.2.1.symm.trans (specific right).2.2.2.1)

theorem beyond_initial (old : 2 ≤ i) (h : earns i k) : ¬Seed k 138 q := by
  intro early
  obtain ⟨base,len,_⟩ := (site i).one_place
    (straight (by decide : 138=138 ∨ 138=394 ∨ 138=650)) (specific h).1 early
  unfold baseAt at base
  unfold lengthAt at len
  split_ifs at base <;> omega

theorem divided_first (h : earns i k) :
    (k%128=59 ∨ k%128=78) ∧ watch k 10 7 1 1 38=.divided := by
  have rem := (specific h).2.2.1
  have base := (site i).base
  have side := bit i
  refine ⟨?_,Lifted.divided base side rem 32⟩
  unfold firstWord start at rem
  split_ifs at rem <;> omega

end Stripes.Share

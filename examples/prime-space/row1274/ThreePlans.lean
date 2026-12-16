import Price1274

/-! Attaining each of the three possible adjacent pairs of extra charges. -/
namespace PrimeWorkshop.Second
open Finset
open Growth (serves)

inductive When | early | middle | late
  deriving DecidableEq

def amended : When → ℕ → List ℕ
  | .early, 2 => [7,67,13,19]
  | .early, 3 => [7,67,13,53,19,31,2]
  | .middle, 2 => [7,127,13]
  | .middle, 3 => [7,67,127,13,19,31,2]
  | .middle, 4 => 127 :: candidate 4
  | .late, 4 => 317 :: candidate 4
  | .late, 5 => 317 :: candidate 5
  | _, k => candidate k

def roster (w : When) (k : ℕ) := (amended w k).toFinset

def first : When → ℕ
  | .early => 2
  | .middle => 3
  | .late => 4

set_option maxHeartbeats 24000000
set_option maxRecDepth 32000

theorem amount (w : When) (k : ℕ) :
    (roster w k).card = price k + if first w ≤ k ∧ k ≤ first w+1 then 1 else 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases w <;> decide +kernel
  | k+7 =>
    have h : first w ≤ 4 := by cases w <;> decide
    have no : ¬ (first w ≤ k+7 ∧ k+7 ≤ first w+1) := by omega
    rw [ite_eq_right no,Nat.add_zero]
    cases w <;> exact size (k+7)

theorem never_drop (w : When) : Monotone (roster w) := by
  apply monotone_nat_of_le_succ
  intro k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases w <;> decide +kernel
  | k+7 => cases w <;> exact Finset.Subset.refl _

theorem enlarge {C D : Pack} {k : ℕ} (ok : serves 1274 k C) (inc : C ⊆ D) :
    serves 1274 k D := by
  intro I hi ne
  obtain ⟨p,hp,t⟩ := ok I hi ne
  exact ⟨p,inc hp,t⟩

theorem low (w : When) (k : ℕ) (lo : k=2 ∨ k=3) :
    serves 1274 k (roster w k) := by
  apply Second.works
  · unfold PrimeRoutes.valid
    rcases lo with rfl|rfl <;> cases w <;> decide +kernel
  rcases lo with rfl|rfl <;> cases w <;> decide +kernel

theorem solves (w : When) : growing (roster w) := by
  refine ⟨never_drop w,?_⟩
  intro k
  match k with
  | 0 | 1 | 6 => cases w <;> exact sound _
  | 2 => exact low w 2 (.inl rfl)
  | 3 => exact low w 3 (.inr rfl)
  | 4 => exact enlarge hit4 (by cases w <;> decide +kernel)
  | 5 => exact enlarge hit5 (by cases w <;> decide +kernel)
  | k+7 => cases w <;> exact sound (k+7)

#print axioms amount
#print axioms never_drop
#print axioms solves
end PrimeWorkshop.Second

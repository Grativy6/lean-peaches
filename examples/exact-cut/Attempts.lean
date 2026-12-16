import Mail

/-! An operational version only permits responses from surviving
sources, and charges every lost attempt, including a partially lost
set of repeats. Verify the reduction to the six-bit mask game. -/
namespace Mailing
open Finset

def received (m erased : Batch) : Mask := fun x => decide (erased x < m x)
def wipe (m : Batch) (k : Mask) : Batch := fun x => if k x then 0 else m x

def attempts : ℕ → Pool → ℕ → ℕ → Prop
  | 0, S, d, _ => d = 0 ∨ solved S
  | r+1, S, d, h => d = 0 ∨ ∃ m : Batch, size m ≤ h ∧
      ∀ w, S w → ∀ b : Batch, (∀ x, b x ≤ m x) → size b < d →
        attempts r (child S (received m b) w) (d-size b) (h-size m)

theorem fewer {r h d t : ℕ} {S : Pool} (yes : wins r S d h) (le : t ≤ d) : wins r S t h := by
  induction r generalizing S d t h with
  | zero =>
    rcases yes with z|sol
    · exact Or.inl (by omega)
    exact Or.inr sol
  | succ r ih =>
    rcases yes with z|⟨m,len,more⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨m,len,fun k w erased =>
      ih (more k w (erased.trans_le le)) (Nat.sub_le_sub_right le _)⟩

theorem all_lost (m b : Batch) :
    missed m (received m b) ≤ size b := by
  apply sum_le_sum
  intro x _
  unfold received
  split <;> simp_all

theorem costs_agree (r : ℕ) (S : Pool) (d h : ℕ) :
    attempts r S d h ↔ wins r S d h := by
  induction r generalizing S d h with
  | zero => rfl
  | succ r ih =>
    rw [attempts,wins]
    apply or_congr_right
    constructor
    · rintro ⟨m,len,more⟩
      refine ⟨m,len,?_⟩
      intro k w er
      by_cases has : ∃ u, child S k w u
      · obtain ⟨u,src,hits⟩ := has
        have ok := more u src (wipe m k) (by intro x; unfold wipe; split <;> simp) er
        rw [ih] at ok
        apply restrict ok
        rintro v ⟨a,same⟩
        refine ⟨a,?_⟩
        intro x asked
        have good : k x = true := by
          cases eq : k x
          · simp [received,wipe,eq] at asked
          rfl
        exact (same x good).trans (hits x good).symm
      exact early (fun u _ hu _ => (has ⟨u,hu⟩).elim) _ _ _
    · rintro ⟨m,len,more⟩
      refine ⟨m,len,?_⟩
      intro w _ b _ erased
      have pay := all_lost m b
      exact (ih ..).mpr (fewer (more _ w (pay.trans_lt erased)) (Nat.sub_le_sub_left pay d))

#print axioms costs_agree
end Mailing

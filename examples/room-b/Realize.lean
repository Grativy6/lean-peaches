import Device

/- A finite-state realization for every optimizer. This supplies
   probabilities, not just support. States count observed stages up to
   the end, so the construction is an upper bound on memory cost only. -/
noncomputable section
namespace Realize
open Pattern Flow GapWord Earned Memory Meter Device Copies
variable {w : Rates} {N b D : ℕ}

theorem honest (k r : ℕ) : 0 ≤ chance k r ∧ chance k r ≤ 1 := by
  unfold chance
  have low : 0 ≤ ((k:ℝ)+(if r=0 then 1 else 0)) := by split <;> positivity
  refine ⟨div_nonneg (by positivity) low,?_⟩
  have small : give k ≤ k := by unfold give; split <;> omega
  have cap : (give k:ℝ) ≤ (k:ℝ)+(if r=0 then 1 else 0) :=
    (by exact_mod_cast small : (give k:ℝ)≤k).trans (le_add_of_nonneg_right (by split <;> norm_num))
  exact div_le_one_of_le₀ cap low

def box (b : ℕ) : Box (Fin (b+4)) where
  init := tick (b+3) 0
  output s z := chance (left b s.val) z.1
  bound _ _ := honest _ _
  advance s _ := tick (b+3) (s.val+1)

theorem state (b : ℕ) (u : Word) : run (box b) u = tick (b+3) u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [run,ih]
    apply Fin.ext
    simp only [box,tick,List.length_cons]
    omega

theorem cases_left (b : ℕ) (u : Word) :
    left b (run (box b) u).val = left b u.length := by
  rw [state]
  change left b (min u.length (b+3)) = _
  by_cases h : u.length ≤ b+3
  · rw [min_eq_left h]
  rw [min_eq_right (by omega : b+3≤u.length),gone (by omega : b+2 < b+3),
    gone (by omega : b+2<u.length)]

theorem implement (a : optimal w b N D) : realizes (box b) w N := by
  intro p e u
  have k : (u++p).length=N+u.length := by simp [e,Nat.add_comm]
  change w (true :: (u++p)).length (GapWord.last (true :: (u++p))) =
    chance (left b (run (box b) u).val) (GapWord.last (u++p)) * weight w (u++p)
  rw [cases_left,weight,GapWord.last,List.length_cons,k]
  exact transition a u.length _ ((in_range _).trans_eq k)

theorem sharp (a : optimal w b N D) :
    realizes (box b) w N ∧
    ∀ (S : Type) [Fintype S] (m : Box S), realizes m w N → b+4 ≤ Fintype.card S :=
  ⟨implement a,fun _ _ _ h => needed a h⟩

theorem ordinary (a : optimal w 0 N D) :
    (∀ r : ℕ, r≤N →
      w (N+1) (N+1) = (if r=0 then 2/5 else 1/2) * w N r) ∧
    (∀ r : ℕ, r≤N+1 →
      w (N+2) (N+2) = (if r=0 then 1/3 else 1/2) * w (N+1) r) ∧
    (∀ r : ℕ, r≤N+2 →
      w (N+3) (N+3) = (if r=0 then 1/2 else 1) * w (N+2) r) ∧
    (∀ i, N+3 ≤ i → w (i+1) (i+1) = 0) := by
  refine ⟨fun r h => ?_,fun r h => ?_,fun r h => ?_,(final_change a).2.2⟩
  · rw [transition a 0 r h]
    by_cases z : r=0 <;> norm_num [chance,left,give,z]
  · rw [transition a 1 r h]
    by_cases z : r=0 <;> norm_num [chance,left,give,z]
  rw [transition a 2 r h]
  by_cases z : r=0 <;> norm_num [chance,left,give,z]

end Realize

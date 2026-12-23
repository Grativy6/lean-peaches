import ShortList
import HighGate

namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples

-- A short list of *small* records. It is checked against the live
-- output of the tree. No lifted digits are supplied by this list.
theorem census18 : forest 18 12 0 = some 168 := by decide +kernel

theorem points : seeds 18 12 =
    [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨3,0,0⟩,⟨4,0,0⟩,⟨37,6,12⟩,
     ⟨933,6,12⟩,⟨6,1,2⟩,⟨7,0,0⟩,⟨8,0,0⟩,⟨9,1,2⟩,⟨10,3,6⟩,
     ⟨26,3,6⟩,⟨11,0,0⟩,⟨12,0,0⟩,⟨13,2,4⟩,⟨14,1,2⟩,⟨15,0,0⟩] := by decide +kernel

theorem price18 : load (seeds 18 12) = 168 :=
  (complete (by decide) census18).2.1

theorem size18 : (seeds 18 12).length = 18 := by rw [points];rfl

theorem active18 {s : Seed} (hs : s ∈ seeds 18 12) : Live 18 s ∧ s.v ≤ 12 :=
  (complete (by decide) census18).1 s hs

theorem corridor (n : ℕ) (hit : Extra n 18) :
    ∃ s ∈ seeds 18 12, ∃ j, n = (lift 18 s j).r :=
  any_stage (by decide) census18 (by decide) hit

theorem eighteen_slots (J : ℕ) : (candidates 18 12 J).length=18*(J+1) := by
  rw [slots,size18]

theorem exposed (n J : ℕ) (lt : n < 2^(4+precision J)) (hit : Extra n 18) :
    n ∈ candidates 18 12 J :=
  covers (J:=J) (by decide) census18 (by decide) hit lt

theorem only_if_needed :
    (∀ n, Extra n 18 → n=37) ↔
      ∀ s ∈ seeds 18 12, ∀ j, truePower 18 (lift 18 s j).r = true → (lift 18 s j).r=37 :=
  beyond_every_stage (by decide) census18 (by decide)

def wants (n : ℕ) := decide (18<n ∧ n ≠ 37) && gate 18 17 n
def Reviewed (s : Seed) := ∀ j : Fin 20,
    wants (lift 18 s j.val).r = true ↔ s.r=14 ∧ j.val=3
instance (s : Seed) : Decidable (Reviewed s) := by unfold Reviewed;infer_instance

theorem request (n : ℕ) (hit : Extra n 18) (other : n ≠ 37) : wants n = true := by
  rw [wants,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨((power_iff n 18).mp hit).1,other⟩,passage (by decide) (by decide +kernel) (Nat.ModEq.refl _) hit⟩

end Window.Rung

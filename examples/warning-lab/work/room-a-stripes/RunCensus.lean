import RunPaths

noncomputable section
namespace Stripes.Run
open Density Frequency Window.Settling Window.Roots Finset

variable {k a d : ℕ}

theorem ten_paths (size : k%8192 ≤ 2048) (entry : k%128=59 ∨ k%128=78) :
    Seed k 10 7 ∧ Stripes.loss (cleared k) 10 7=0 ∧
    Trail k 138 8 (endCost (k%8192)) := by
  have high : symbol k 138 8=3 := by
    rcases entry with u|v
    · exact (ten_odd (by omega : k%2=1)).2.1.mpr u
    · exact (ten_even (by omega : k%2=0)).2.1.mpr v
  have shape : Shape 10 4 3 := ⟨by decide,by decide,by decide⟩
  obtain ⟨seed,z⟩ := shape.transferred (by decide : 10 < 2^7) high
  refine ⟨seed,z,?_⟩
  let i := k%8192/128
  have le : i < 16 := by unfold i;omega
  have list := all_paths ⟨i,le⟩
  have test : track (k%8192) 138 8 (endCost (k%8192)) (routes (k%8192)) := by
    rcases entry with u|v
    · rw [show k%8192=128*i+59 by unfold i;omega]
      exact list.1
    · rw [show k%8192=128*i+78 by unfold i;omega]
      exact list.2
  exact track_sound rfl (by decide) high test

theorem local_cost (lo : a < 2^d) (cost : Stripes.loss (cleared k) a d=2) :
    (places k).card+2 ≤ k := by
  rw [cleared_loss] at cost
  exact places_of_gap (cost ▸ loss_le (segment k k) lo)

theorem Trail.count (lo : a < 2^d) (hit : Trail k a d 2) : (places k).card+2 ≤ k := by
  generalize eq : 2=v at hit
  induction hit with
  | gone _ _ _ paid => exact local_cost lo paid
  | divided => contradiction
  | left _ _ _ _ ih => exact ih (by rw [pow_succ];omega) eq
  | right _ _ _ _ ih => exact ih (by rw [pow_succ];omega) eq

def predicts (b : ℕ) : Bool := decide (
  ((b%32=14 ∨ b%32=27) ∧ endCost b=2) ∨ b=29 ∨ b=1012 ∨ b=1053 ∨ b=2036)

/-- The finite prediction carries to these whole 14-bit classes as
    a lower bound. No upper bound on future losses is inferred. -/
theorem prediction (small : k%16384 ≤ 2048) (hit : predicts (k%16384)) :
    (places k).card+2 ≤ k := by
  have pair : k%8192=k%16384 := by omega
  rw [predicts,decide_eq_true_eq] at hit
  rcases hit with ⟨stripe,price⟩|special
  · by_cases move : k%128=59 ∨ k%128=78
    · have path := (ten_paths (by omega) move).2.2
      rw [pair,price] at path
      exact Trail.count (by decide) path
    · apply local_cost (by decide : 10 < 2^7)
      rw [first_loss,ite_eq_left (by omega)]
  · by_cases right : k%16384=2036
    · exact local_cost (by decide : 4114 < 2^13) (after_2036 right).2.2.2
    apply local_cost (by decide : 18 < 2^12)
    by_cases even : k%2=0
    · rw [(eighteen_even even).2.2 12 (by decide),ite_eq_left (by omega)]
    · rw [(eighteen_odd (by omega : k%2=1)).2.2 12 (by decide),ite_eq_left (by omega)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem size127 : ((List.range 2049).filter predicts).length=127 := by decide +kernel

/-- The size and meaning of the list travel together. Every entry
    certifies at least two missing places for a whole 14-bit ending. -/
theorem census_classes :
    let inputs := (List.range 2049).filter predicts
    inputs.length=127 ∧ inputs.Nodup ∧
    ∀ x ∈ inputs, ∀ k, k%16384=x → (places k).card+2 ≤ k := by
  refine ⟨size127,List.Nodup.filter _ List.nodup_range,?_⟩
  intro x mem k rem
  obtain ⟨early,hit⟩ := List.mem_filter.mp mem
  have := List.mem_range.mp early
  exact prediction (by omega) (by rwa [rem])

end Stripes.Run

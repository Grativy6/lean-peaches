import Ladder

/- A numerical client of the structural bound. No measured value
   or outside selection rule enters this computation. -/
noncomputable section
namespace Sixteen
open GapWord Pattern Flow Hidden Earned Packets Survivors
variable {μ : Tree} {w : Rates} {D : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem numbers :
    Survivors.minimum false 16=42 ∧ Survivors.minimum true 16=23376 := by decide

theorem ordinary (m : RoomB.minimum w 16 D) (k : keeps μ w 16 D) :
    42 ≤ Survivors.count μ 16 ∧
      (tagged μ 16 D → 23376 ≤ Survivors.count μ 16) := by
  have a := RoomB.bridge.mp m
  rw [← numbers.1,← numbers.2]
  exact ⟨bound a k (by simp),fun t => bound a k (fun _ => t)⟩

theorem exact (m : RoomB.minimum w 16 D) :
    IsLeast (Sharp.outcomes w 16 D false) 42 ∧
    IsLeast (Sharp.outcomes w 16 D true) 23376 := by
  rw [← numbers.1,← numbers.2]
  exact ⟨Sharp.exact_minimum m false,Sharp.exact_minimum m true⟩

theorem before :
    Survivors.minimum false 15=41 ∧ Survivors.minimum true 15=23375 := by
  have c (b : Bool) := (Increment.one_more b 15).mpr (by exact ⟨4,rfl⟩)
  have first := c false
  have second := c true
  have := numbers
  norm_num at first second
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem after :
    Survivors.minimum false 17=44 ∧ Survivors.minimum true 17=23394 := by
  have c : Increment.bill false 17=4 ∧ Increment.bill true 17=36 := by decide
  have first := Increment.step false 16
  have second := Increment.step true 16
  have := numbers
  norm_num at first second
  omega

end Sixteen

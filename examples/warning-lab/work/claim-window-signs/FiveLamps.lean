import ReadingPrice
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem fewer : ∀ m : Fin 1024, bill m.val<5 → ¬keeps m.val := by decide +kernel

theorem minimum (b : ℕ) :
    (∃ m : Fin 1024, bill m.val≤b ∧ keeps m.val) ↔ 5≤b := by
  constructor
  · rintro ⟨m,cost,ok⟩
    exact le_trans (le_of_not_gt (fun l => fewer m l ok)) cost
  intro h
  exact ⟨964,le_trans five.2.le h,five.1⟩

end Window.Signs

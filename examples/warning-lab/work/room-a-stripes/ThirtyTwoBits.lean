import LongSpacing

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {M E : ℕ}

/-- A wider calibration for longer runs. The even word suffices
    since the stopping time is shared by the two parity classes. -/
def wideShift (a : ℕ) :=
  if a=138 then 89116784 else if a=394 then 626077758 else 793092294

def h64 (a : ℕ) := if a=138 then 617880378662148282685796116558
  else if a=394 then 2253467434383640076080463863246 else 8111118912216139790138772525646

def h65 (a : ℕ) := if a=138 then 35004546824359990852473970485326
  else if a=394 then 8761725856725383621569998347726 else 23258327923014877483886511886926

set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

theorem wide_data (base : a=138 ∨ a=394 ∨ a=650) :
    Readable a 0 64 (h64 a) ∧ Readable a 0 65 (h65 a) ∧
      Step (h64 a) (h65 a) 64 (wideShift a) 32 ∧ wideShift a%2^14=shift a 0 := by
  let u := if a=138 then 197 else if a=394 then 165 else 166
  have first : ticket (headAt a 64) (h64 a) 103 163 u := by
    unfold u
    rcases base with rfl|rfl|rfl <;> unfold ticket <;> decide +kernel
  have next : ticket (headAt a 65) (h65 a) 105 166 (u+3) := by
    unfold u
    rcases base with rfl|rfl|rfl <;> unfold ticket <;> decide +kernel
  refine ⟨⟨?_,ticket_high first⟩,⟨?_,ticket_high next⟩,?_,?_⟩
  all_goals rcases base with rfl|rfl|rfl <;> first | decide | (unfold Step Nat.ModEq;decide)

theorem wide_test (p : Prefix A a n) (old : 64 ≤ n)
    (c : Choice A (start a 0) (rate a 0) x C D W) (s : Stops A x E)
    (later : n+32 ≤ M) (last : Readable a 0 M y) (width : q ≤ 32) :
    n+q < E ↔ (block y n q+wideShift a)%2^q=0 := by
  obtain ⟨first,next,step,_⟩ := wide_data p.base
  have eq := from_longer p.base (by decide : 0 < 2) (by decide) first next (by decide)
    step old (read_choice p (by decide) c) later last
  have delay := starts_late p (by decide) c s (by have := early_bound a;omega)
  rw [more_zero p s delay,add_shift eq width]

end Stripes.BorrowTime

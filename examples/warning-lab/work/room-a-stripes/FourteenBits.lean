import PropagationBit
import StopTicket

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

def shift (a r : ℕ) := if a=138 then (if r=0 then 4208 else 12177)
  else if a=394 then (if r=0 then 12350 else 4035)
  else (if r=0 then 8390 else 7995)

def h40 (a r : ℕ) := if a=138 then (if r=0 then 11202594773919822 else 24826202245044283)
  else if a=394 then (if r=0 then 28320718569725390 else 7708078449238971)
  else (if r=0 then 2287143653446222 else 33741653365518395)

def h41 (a r : ℕ) := if a=138 then (if r=0 then 69872535232047182 else 74243752355436603)
  else if a=394 then (if r=0 then 41899687172758990 else 102216600414725051)
  else (if r=0 then 119598437267378766 else 24517850320105531)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem at40 (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) :
    Readable a r 40 (h40 a r) := by
  let last := if a=138 then 59 else if a=394 then 60 else 61
  let fee := if a=138 then 61 else 62
  have test : ticket (headAt a 40) (h40 a r) 55 last fee := by
    unfold last fee
    rcases base with rfl|rfl|rfl <;> interval_cases r <;> unfold ticket <;> decide +kernel
  refine ⟨?_,ticket_high test⟩
  rcases base with rfl|rfl|rfl <;> interval_cases r <;> decide

theorem at41 (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) :
    Readable a r 41 (h41 a r) := by
  have test : ticket (headAt a 41) (h41 a r) 57 94 96 := by
    rcases base with rfl|rfl|rfl <;> interval_cases r <;> unfold ticket <;> decide +kernel
  refine ⟨?_,ticket_high test⟩
  rcases base with rfl|rfl|rfl <;> interval_cases r <;> decide

theorem calibration (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) :
    Step (h40 a r) (h41 a r) 40 (shift a r) 14 := by
  rcases base with rfl|rfl|rfl <;> interval_cases r <;> unfold Step Nat.ModEq <;> decide

/-- A single shift per base and parity predicts the next fourteen
    bits at every height. -/
theorem fixed_step (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (old : 40 ≤ n)
    (l : Readable a r n x) (h : Readable a r (n+1) y) :
    Step x y n (shift a r) 14 :=
  follows base bit (by decide) (at40 base bit) (at41 base bit) (by decide)
    (calibration base bit) old l h

end Stripes.BorrowTime

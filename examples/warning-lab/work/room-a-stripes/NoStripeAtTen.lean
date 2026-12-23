import TieDigits
import StripeOrigin

namespace Stripes.Stride
open Window.Settling

theorem four_five : Tie 4 4 5 0 :=
  ⟨by decide,by unfold Crosses;decide,by decide,by decide⟩

theorem ending_twenty (x : ℕ) : (input 4 x+4)%32=20 := by
  unfold input
  omega

theorem quiet_ten (x : ℕ) : loss (cleared (input 4 x+4)) 10 7=0 := by
  rw [first_loss,ending_twenty]
  norm_num

/-- The first error at a new sample can cancel to any prescribed
    order here. That error alone is not a certificate for this split. -/
theorem every_height (e : ℕ) :
    ∃ x < 2^(e+1), OrderTwo (19+e) (correction (input 4 x) 4 10) ∧
      (input 4 x+4)%32=20 ∧ loss (cleared (input 4 x+4)) 10 7=0 := by
  obtain ⟨x,small,hit⟩ := four_five.all_orders e
  refine ⟨x,small,?_,ending_twenty x,quiet_ten x⟩
  have ord := transfer_error (input_order 4 x) (show 4 < 10 by decide)
    (show OrderTwo (offset 4 0+e) (residual (input 4 x) 4 (10-4-1)) from hit)
  rwa [show 4+10+(offset 4 0+e)=19+e by unfold offset;omega] at ord

end Stripes.Stride

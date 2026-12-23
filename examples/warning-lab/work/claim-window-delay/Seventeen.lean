import ByFactors
namespace Window.Delay
open Window.Warning

def six : List Clock := [⟨19,18⟩,⟨29,28⟩,⟨37,36⟩,⟨41,20⟩,⟨31,5⟩,⟨67,66⟩]

-- A separate check for every factor of the stopping divisor, including
-- the rows rejected by the degree test. No degree calculation is used.
def eighteen : List Clock :=
  [⟨19,18⟩,⟨29,28⟩,⟨37,36⟩,⟨41,20⟩,⟨43,14⟩,⟨53,52⟩,⟨59,58⟩,
   ⟨61,60⟩,⟨67,66⟩,⟨73,9⟩,⟨79,39⟩,⟨103,51⟩,⟨107,106⟩,⟨113,28⟩,
   ⟨131,130⟩,⟨139,138⟩,⟨181,180⟩,⟨269,268⟩]

theorem six_checked : Checked 17 six := by decide +kernel
theorem full_checked : Checked 17 eighteen := by decide +kernel

theorem tally : Window.Block.stop (17/2)=12252240 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem done : remains 17 eighteen 12252240=[] := by decide +kernel

theorem count_free (n : ℕ) : Extra n 17 ↔ n=35 :=
  by_factors (by decide : 3≤17) (by decide) tally full_checked done n

theorem at_thirty_eight :
    disagrees 17 38 ⟨19,18⟩ ⟨29,28⟩=true ∧
    (38%19)%2=0 ∧ (38%29)%2=1 := by decide +kernel

theorem direct_38 : ¬Extra 38 17 :=
  impossible (by decide) (by decide) (by decide : Valid 17 ⟨19,18⟩)
    (by decide : Valid 17 ⟨29,28⟩) at_thirty_eight.1

end Window.Delay

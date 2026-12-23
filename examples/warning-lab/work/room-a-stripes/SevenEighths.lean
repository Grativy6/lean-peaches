import RightReturns

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

theorem next_free (high : 14 ≤ D) (miss : symbol k (138+2^D) (D+1)≠3) :
    loss (cleared k) (138+2^D) (D+1)=0 := by
  have low : 138 < 2^D := (by decide : 138 < 2^14).trans_le (Nat.pow_le_pow_right (by decide) high)
  have cap := cap138 k high
  have flow := Flow.balance k low
  have lo : 138+2^D < 2^(D+1) := by rw [pow_succ];omega
  have no : ¬Seed k (138+2^D) (D+1) := by
    intro entry
    have small := (locate (by omega) entry).short
    rw [show D+1+1=D+2 by omega] at small
    have := two_more (by omega : 5 ≤ D)
    omega
  exact (last_two le_rfl lo (by omega) (by omega) no).2.2

theorem next_size {i : ℕ} (low : 138 < 2^D) (here : symbol k (138+2^D) (D+1)=3)
    (data : afterPair k D i) : loss (cleared k) (138+2^D) (D+1)+2*i=4 := by
  have eq := Flow.balance k (show 138+2^D < 2^(D+1) by rw [pow_succ];omega)
  rw [here,data.1,data.2] at eq
  omega

theorem even_child (k : ℕ) :
    loss (cleared k) (138+2^70) 71=if k%2^77=83257445024243811084366 then 2 else 0 := by
  by_cases pass : k%2^76=evenX
  · have here := (send_again k (by decide : 14 ≤ 70)).mpr (Or.inl ⟨rfl,pass⟩)
    have pair := after_even pass
    split at pair <;> (have eq := next_size (by decide) here pair
                       rw [show 70+1=71 by rfl] at eq
                       split <;> omega)
  have no := mt (send_again k (by decide : 14 ≤ 70)).mp (by omega)
  rw [next_free (by decide) no,ite_eq_right (by unfold evenX at pass;omega)]

theorem odd_child (k : ℕ) :
    loss (cleared k) (138+2^72) 73=if k%2^75=oddX then 2 else 0 := by
  by_cases pass : k%2^74=oddX
  · have here := (send_again k (by decide : 14 ≤ 72)).mpr (Or.inr ⟨rfl,pass⟩)
    have pair := after_odd pass
    split at pair <;> (have eq := next_size (by decide) here pair
                       rw [show 72+1=73 by rfl] at eq
                       split <;> omega)
  have no := mt (send_again k (by decide : 14 ≤ 72)).mp (by omega)
  rw [next_free (by decide) no,ite_eq_right (by unfold oddX at *;omega)]

/-- On each 74-bit even entry and each 72-bit odd entry, seven
    of the eight further words lose the pair. The last separates. -/
theorem even_total (k : ℕ) :
    loss (cleared k) 138 70+loss (cleared k) (138+2^70) 71 =
      if k%2^74=evenX ∧ k%2^77≠evenX then 2 else 0 := by
  rw [late_loss k (by decide),lateTest,even_child]
  unfold evenX oddX
  split_ifs <;> omega

theorem odd_total (k : ℕ) :
    loss (cleared k) 138 72+loss (cleared k) (138+2^72) 73 =
      if k%2^72=1745151667409802762299 ∧ k%2^75≠30079350564627674044475 then 2 else 0 := by
  rw [late_loss k (by decide),lateTest,odd_child]
  unfold evenX oddX
  split_ifs <;> omega

end Stripes.Reentry

import Endpoints
import OneSpare

/- The observed weights at gap 16, with both endpoints represented
   at gap 17+d at minimum capacity. The deadline is a parameter. -/
noncomputable section
namespace Deadline
open Flow Pattern Settlement Ballot TwoEnds Endpoints Comparison

theorem earlier {w} (d : ℕ) (p : present w (16+d) (capacity (16+d))) (a : Test) :
    rate a w 16=rate a (Single.plan 16 (2^d) 0) 16 := by
  unfold rate subtotal
  apply Finset.sum_congr rfl
  intro i g
  have l := Finset.mem_range.mp g
  rw [earlier_plan p (N:=16) (by omega) (by omega),Nat.add_sub_cancel_left]

theorem deadline (d : ℕ) : (2:ℕ)^d=4 ↔ d=2 := by
  constructor
  · intro e
    by_cases l : d<2
    · have u := Nat.pow_le_pow_right (n:=2) (by decide) (show d≤1 by omega)
      omega
    by_cases h : 3≤d
    · have u := Nat.pow_le_pow_right (n:=2) (by decide) h
      omega
    omega
  rintro rfl
  rfl

theorem unique_fit {w} (d : ℕ) (p : present w (16+d) (capacity (16+d))) (a : Test) :
    inside (rate a w 16) ↔ d=2 ∧ numerator a 16=2359 ∧ a 0 0=true := by
  rw [earlier d p,OneSpare.all_ballots _ (by positivity),deadline]

theorem selected_iff {w} (d : ℕ) (p : present w (16+d) (capacity (16+d))) :
    inside (rate (by_row pick) w 16) ↔ 17+d=19 := by
  rw [unique_fit d p,selected_count,show by_row pick 0 0=true by decide]
  simp
  omega

theorem at_19 {w} (p : present w 18 (capacity 18)) :
    (∀ H, 19≤H → w H 0 = 1/262145) ∧
    (∀ H, 19≤H → w (H+1) (H+1)=0) ∧
    rate (by_row pick) w 16=9437/262145 ∧
    floorShare < (1:ℝ)/262145 := by
  refine ⟨fun H l => ?_,fun _ l => no_new p (by decide) l,?_,?_⟩
  · rw [remains p (by decide) l]
    norm_num [amount,capacity]
  · rw [earlier 2 p]
    exact OneSpare.example_hit.2.1
  norm_num [floorShare]

end Deadline

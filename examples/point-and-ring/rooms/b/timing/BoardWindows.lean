import ChargeClock
import TwoWindows

/-! Use the tangential component at (2,0) and the original integral of
outward power as the common reference. Each experiment starts afresh. -/
noncomputable section
namespace RingLab.Windows
open Real RingLab.Reference RingLab.ChargeClock

def readable : Set ℝ := {t | 0 ≤ t ∧
  Possible (v 1 (width 2 0.5 t) 2 0) (v 1 (width 2 0.5 t) 2 0)
    prior 0.00093 0.01 (earned 1 2 0.5 2 t)}

theorem same_speed {t : ℝ} (ht : 0 ≤ t) :
    v 1 (width 2 0.5 t) 2 0 = speed t := by
  have pos : 0 < 1+t := by linarith
  have h : -(2^2+0^2:ℝ)/width 2 0.5 t = (↑(2:ℕ):ℝ)*(-1/(1+t)) := by
    unfold width
    norm_num
    field_simp
    ring
  rw [v,ω,h,exp_nat_mul]
  unfold speed small coord width
  field_simp
  ring

theorem same_work {t : ℝ} (ht : 0 ≤ t) : earned 1 2 0.5 2 t = charge t := by
  have pos : 0 < 1+t := by linarith
  have a : z (width 2 0.5 t) 2 = coord t := by
    unfold z width coord; norm_num; field_simp; ring
  have b : -coord t = (↑(4:ℕ):ℝ)*(-1/(1+t)) := by unfold coord; push_cast; ring
  have c : -(4:ℝ) = (↑(4:ℕ):ℝ)*(-1) := by norm_num
  rw [work_to_date _ (by norm_num) (by norm_num) (by norm_num) ht,a,
    show z 2 2 = 4 by norm_num [z],four,four,b,c,exp_nat_mul,exp_nat_mul]
  unfold scale charge small poly
  ring

theorem on_board {t : ℝ} (ht : 0 ≤ t) : t ∈ readable ↔ canRead t := by
  simp only [readable,Set.mem_ofPred_eq,ht,true_and,same_speed ht,same_work ht,canRead]

theorem board_one_zero_one :
    (0.63:ℝ) ∈ readable ∧ (0.75:ℝ) ∉ readable ∧ (0.86:ℝ) ∈ readable :=
  ⟨(on_board (by norm_num)).mpr one_zero_one.1,
    fun h => one_zero_one.2.1 ((on_board (by norm_num)).mp h),
    (on_board (by norm_num)).mpr one_zero_one.2.2⟩

theorem separate_windows : ¬ IsPreconnected readable := by
  intro h
  exact board_one_zero_one.2.1 (h.ordConnected.out board_one_zero_one.1
    board_one_zero_one.2.2 (show (0.75:ℝ) ∈ Set.Icc 0.63 0.86 from
      ⟨by norm_num,by norm_num⟩))

#print axioms board_one_zero_one
#print axioms separate_windows
end RingLab.Windows

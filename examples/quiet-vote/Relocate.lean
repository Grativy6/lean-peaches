import Single

/- Reassigning the eventual stop while preserving an entire answer.
   Tests that keep whole last-change rows see the stop only through
   their answer on that row. -/
noncomputable section
namespace Relocate
open Pattern Flow Moving Reserve Floor Settlement Ballot QuietShare FollowUp Finset

theorem pure (q : ℕ → Bool) {N H j} (l : j≤N) (p : N≤H) :
    subtotal (by_row q) (stop j) N H = if q j then 1 else 0 := by
  rw [subtotal,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le l))]
  · rw [Ballot.column,stop,ite_eq_right (not_lt.mpr (l.trans p)),ite_eq_left rfl]
    split
    · exact mul_inv_cancel₀ (size_pos j).ne'
    simp
  intro i _ ne
  simp [stop,ne,not_lt.mpr (l.trans p)]

theorem identical (q : ℕ → Bool) {N j k} (l : j≤N) (m : k≤N)
    (e : q j=q k) (x : ℝ) :
    rate (by_row q) (Parking.blend j x) N = rate (by_row q) (Parking.blend k x) N := by
  rw [rate,rate,mix,mix,pure q l le_rfl,pure q m le_rfl,e]

theorem same_total {N H j} (l : j≤N) (p : N≤H) (x : ℝ) :
    held (Parking.blend j x) N H = held (Parking.blend 0 x) N H := by
  let q := fun _ : ℕ => true
  have e : ∀ w, held w N H = subtotal (by_row q) w N H := by
    intro w
    refine sum_congr rfl ?_
    intro i _
    rw [Ballot.column,observe,ite_eq_left (show q i=true by rfl)]
  rw [e,e,mix,mix,pure q l p,pure q (Nat.zero_le _) p]

theorem zero_quiet {N j} (l : j≤N) (p : 0<j)
    {x : ℝ} (lo : 0≤x) (up : x≤1) (y : ℝ) :
    forcesAt (Parking.blend j x) N 0 y ↔ y≤0 := by
  have h := Parking.legal j lo up
  have m : light (Parking.blend j x) N 0 := by
    refine ⟨Nat.zero_le _,?_⟩
    intro i _
    simp only [Parking.blend,stop,ite_eq_right (not_lt.mpr l),
      ite_eq_right p.ne,mul_zero,add_zero]
    apply le_add_of_nonneg_right
    have := size_pos j
    split <;> positivity
  rw [row_floor h m (Nat.zero_le _),sub_self,mul_zero]

end Relocate

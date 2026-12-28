import Prune10
namespace Window.Digit

-- Separate kernels for the larger pivots. A shared false result would also
-- be definitionally equal across moduli, so dispatch by index explicitly.
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
theorem empty_head {x : ℕ} {xs : List ℕ} {f : ℕ → Bool} (a : f x=false) (b : xs.any f=false) :
    (x::xs).any f=false := by rw [List.any_cons,a,b];rfl
theorem early : (List.range 13).any passed=false := by decide +kernel
theorem no13_1 : attempt 13 1=false := by decide +kernel
theorem no13 : passed 13=false := by
  rw [passed,show pivots 13=[1] by decide +kernel]
  exact empty_head no13_1 (rfl)

theorem no14_1 : attempt 14 1=false := by decide +kernel
theorem no14_2 : attempt 14 2=false := by decide +kernel
theorem no14_7 : attempt 14 7=false := by decide +kernel
theorem no14 : passed 14=false := by
  rw [passed,show pivots 14=[1,2,7] by decide +kernel]
  exact empty_head no14_1 (empty_head no14_2 (empty_head no14_7 (rfl)))

theorem no15_1 : attempt 15 1=false := by decide +kernel
theorem no15_3 : attempt 15 3=false := by decide +kernel
theorem no15_5 : attempt 15 5=false := by decide +kernel
theorem no15 : passed 15=false := by
  rw [passed,show pivots 15=[1,3,5] by decide +kernel]
  exact empty_head no15_1 (empty_head no15_3 (empty_head no15_5 (rfl)))

theorem no16_1 : attempt 16 1=false := by decide +kernel
theorem no16_2 : attempt 16 2=false := by decide +kernel
theorem no16_4 : attempt 16 4=false := by decide +kernel
theorem no16_8 : attempt 16 8=false := by decide +kernel
theorem no16 : passed 16=false := by
  rw [passed,show pivots 16=[1,2,4,8] by decide +kernel]
  exact empty_head no16_1 (empty_head no16_2 (empty_head no16_4 (empty_head no16_8 (rfl))))

theorem no17_1 : attempt 17 1=false := by decide +kernel
theorem no17 : passed 17=false := by
  rw [passed,show pivots 17=[1] by decide +kernel]
  exact empty_head no17_1 (rfl)

theorem no18_1 : attempt 18 1=false := by decide +kernel
theorem no18_2 : attempt 18 2=false := by decide +kernel
theorem no18_3 : attempt 18 3=false := by decide +kernel
theorem no18_6 : attempt 18 6=false := by decide +kernel
theorem no18_9 : attempt 18 9=false := by decide +kernel
theorem no18 : passed 18=false := by
  rw [passed,show pivots 18=[1,2,3,6,9] by decide +kernel]
  exact empty_head no18_1 (empty_head no18_2 (empty_head no18_3 (empty_head no18_6 (empty_head no18_9 (rfl)))))

theorem no19_1 : attempt 19 1=false := by decide +kernel
theorem no19 : passed 19=false := by
  rw [passed,show pivots 19=[1] by decide +kernel]
  exact empty_head no19_1 (rfl)

theorem none_small {q : ℕ} (h : q<20) : passed q=false := by
  by_cases lo : q<13
  · cases t : passed q with
    | false => rfl
    | true =>
      have z : (List.range 13).any passed=true :=
        List.any_eq_true.mpr ⟨q,List.mem_range.mpr lo,t⟩
      exact Bool.noConfusion (early.symm.trans z)
  · interval_cases q
    · exact no13
    · exact no14
    · exact no15
    · exact no16
    · exact no17
    · exact no18
    · exact no19

end Window.Digit

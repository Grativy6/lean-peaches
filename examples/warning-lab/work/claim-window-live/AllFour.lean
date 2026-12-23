import Meaning
import FourteenSwaps

namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

theorem only14 : Only 14 := fun n h => (fourteen_iff n).mp h

theorem first_fourteen (w : ℕ) :
    Predict (segment 14 w) 14 15 2 ↔ 14≤w :=
  (exact_window (by decide : 0<14)).trans (and_iff_left only14)

theorem ten_fixed :
    IsLeast {d | ∃ p : Fin d → ℕ, Predict (taps 14 p) 14 15 2} 10 := by
  refine ⟨⟨ten,ten_iff.mpr only14⟩,?_⟩
  rintro d ⟨p,h⟩
  exact le_of_not_gt (fun lt => fewer lt p h)

theorem eight_adaptive :
    IsLeast {d | ∃ p : Plan d, Predict (record (k:=14) p) 14 15 2} 8 := by
  refine ⟨⟨eight,eight_iff.mpr only14⟩,?_⟩
  rintro d ⟨p,h⟩
  exact eight_floor p h

theorem eight_flag : IsLeast {d | EarlyFlag d} 8 :=
  ⟨flag_upper only14,fun _ h => flag_lower h⟩

theorem five_adaptive : IsLeast {d | Early d} 5 :=
  ⟨five_suffices only14,fun _ h => early_floor h⟩

theorem two_control : ¬Predict (Trace 2 1) 2 3 2 := by
  intro h
  have := (one_private (by decide : 0<2)).mp h _ ((two_iff 90).mpr (Or.inr rfl))
  omega

theorem three_control : ¬Predict (Trace 3 1) 3 4 2 := by
  intro h
  have := (one_private (by decide : 0<3)).mp h _ ((three_iff 23).mpr (Or.inr rfl))
  omega

theorem sixteen_frontier :
    Predict (segment 16 16) 16 17 2 ↔ ∀ n, Extra n 16 → n=33 :=
  (exact_window (by decide : 0<16)).trans (and_iff_right le_rfl)

end Window.Live

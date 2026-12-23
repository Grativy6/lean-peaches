import Binomial

/- The proof of the reduction works with arbitrary naturals.
   Here the only bounded parameter is the allowance k.
   Each concrete tree is checked separately to limit peak memory. -/
namespace Window.Binary
open Window.Warning
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem exception : oddAfter 1 = [23] := by decide +kernel
private theorem later5 : oddAfter 2 = [] := by decide +kernel
private theorem later7 : oddAfter 3 = [] := by decide +kernel
private theorem later9 : oddAfter 4 = [] := by decide +kernel
private theorem later11 : oddAfter 5 = [] := by decide +kernel
private theorem later13 : oddAfter 6 = [] := by decide +kernel
private theorem later15 : oddAfter 7 = [] := by decide +kernel
private theorem later17 : oddAfter 8 = [] := by decide +kernel
private theorem later19 : oddAfter 9 = [] := by decide +kernel
private theorem later21 : oddAfter 10 = [] := by decide +kernel
private theorem later23 : oddAfter 11 = [] := by decide +kernel
private theorem later25 : oddAfter 12 = [] := by decide +kernel
private theorem later27 : oddAfter 13 = [] := by decide +kernel
private theorem later29 : oddAfter 14 = [] := by decide +kernel
private theorem later31 : oddAfter 15 = [] := by decide +kernel
private theorem later33 : oddAfter 16 = [] := by decide +kernel
private theorem later35 : oddAfter 17 = [] := by decide +kernel
private theorem later37 : oddAfter 18 = [] := by decide +kernel
private theorem later39 : oddAfter 19 = [] := by decide +kernel
private theorem later41 : oddAfter 20 = [] := by decide +kernel

theorem odd_to_forty_one (m n : Nat) (lo : 2 ≤ m) (hi : m ≤ 20) :
    Extra n (2*m+1) ↔ n = 2*(2*m+1)+1 := by
  have empty : oddAfter m = [] := by
    have options : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact later5
    · exact later7
    · exact later9
    · exact later11
    · exact later13
    · exact later15
    · exact later17
    · exact later19
    · exact later21
    · exact later23
    · exact later25
    · exact later27
    · exact later29
    · exact later31
    · exact later33
    · exact later35
    · exact later37
    · exact later39
    · exact later41
  rw [odd_result m n (by omega),empty]
  simp

theorem three_again (n : Nat) : Extra n 3 ↔ n = 7 ∨ n = 23 := by
  have h := odd_result 1 n (by decide)
  rw [exception,List.mem_singleton] at h
  exact h

end Window.Binary

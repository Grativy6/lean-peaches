import ThirteenSwaps

/- Optional longer replay. Split the finite kernel calculations so
   a reader can dispose of the intermediate reductions between them. -/
namespace Window.Warning
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

private theorem runs5 : Odd.winners 2 = [11] := by decide +kernel
private theorem runs7 : Odd.winners 3 = [15] := by decide +kernel
private theorem runs9 : Odd.winners 4 = [19] := by decide +kernel
private theorem runs11 : Odd.winners 5 = [23] := by decide +kernel
private theorem runs13 : Odd.winners 6 = [27] := by decide +kernel
private theorem runs15 : Odd.winners 7 = [31] := by decide +kernel
private theorem runs17 : Odd.winners 8 = [35] := by decide +kernel
private theorem runs19 : Odd.winners 9 = [39] := by decide +kernel
private theorem runs21 : Odd.winners 10 = [43] := by decide +kernel
private theorem runs23 : Odd.winners 11 = [47] := by decide +kernel
private theorem runs25 : Odd.winners 12 = [51] := by decide +kernel
private theorem runs27 : Odd.winners 13 = [55] := by decide +kernel

theorem odd_to_twenty_seven (m n : Nat) (lo : 2 ≤ m) (hi : m ≤ 13) :
    Extra n (2*m+1) ↔ n = 2*(2*m+1)+1 := by
  have h := Odd.winners_iff m n (by omega)
  have hit : Odd.winners m = [2*(2*m+1)+1] := by
    have options : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact runs5
    · exact runs7
    · exact runs9
    · exact runs11
    · exact runs13
    · exact runs15
    · exact runs17
    · exact runs19
    · exact runs21
    · exact runs23
    · exact runs25
    · exact runs27
  rw [hit,List.mem_singleton] at h
  exact h.symm

#print axioms odd_to_twenty_seven
end Window.Warning

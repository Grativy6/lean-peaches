import Calendar
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar

-- Split. Admit this turn word and its complement at every input.
def a0 (k : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 15][k]?.getD 0
def b0 (k : Nat) : Nat := [1, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 4, 5, 6, 7, 5, 6, 7, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 16, 10, 11, 12, 13, 14, 15, 16, 11, 12, 13, 14, 15, 16, 12, 13, 14, 15, 16, 13, 14, 15, 16, 14, 15, 16, 15, 16, 16][k]?.getD 0
def word0 (k : Nat) : Bool := [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true][k]?.getD false
theorem scheduleReceipt (n : Nat) (hn : 3 ≤ n) : both (Checked n 17 64 a0 b0 (Phases word0)) (deny (Protected n 17 allOn (Phases word0))) := by
  have fit : FitsDates 17 64 a0 b0 := by
    intro k hk; change k<64 at hk
    iterate 64
      cases k
      case zero => exact ⟨by unfold ltN; decide, by unfold ltN; decide⟩
      rename_i k
    omega
  have same : Quiet 64 a0 b0 word0 := by
    intro k hk; change k<64 at hk
    iterate 64
      cases k
      case zero => rfl
      rename_i k
    omega
  exact witness_law n 17 64 a0 b0 word0 hn fit same
    ⟨0,8,by unfold ltN;decide,by unfold ltN;decide,fun e => Bool.noConfusion (show false=true from e)⟩

import Calendar
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar

-- Connected. Prove every color equals the root using only the returned tree.
private def a0 (k : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][k]?.getD 0
private def b0 (k : Nat) : Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][k]?.getD 0
example (n : Nat) (hn : 3 ≤ n) : Enough n 17 16 a0 b0 := by
  have fit : FitsDates 17 16 a0 b0 := by
    intro k hk; change k<16 at hk
    iterate 16
      cases k
      case zero => exact ⟨by unfold ltN; decide, by unfold ltN; decide⟩
      rename_i k
    omega
  apply escalate_law n 17 16 a0 b0 hn (by unfold leN two;decide) fit
  intro q quiet
  have root : ∀ k,k<17 → q 0=q k := by
    have h0 : q 0=q 0 := rfl
    have h1 : q 0=q 1 := Eq.trans h0 (quiet 0 (by unfold ltN;decide))
    have h2 : q 0=q 2 := Eq.trans h0 (quiet 1 (by unfold ltN;decide))
    have h3 : q 0=q 3 := Eq.trans h0 (quiet 2 (by unfold ltN;decide))
    have h4 : q 0=q 4 := Eq.trans h0 (quiet 3 (by unfold ltN;decide))
    have h5 : q 0=q 5 := Eq.trans h0 (quiet 4 (by unfold ltN;decide))
    have h6 : q 0=q 6 := Eq.trans h0 (quiet 5 (by unfold ltN;decide))
    have h7 : q 0=q 7 := Eq.trans h0 (quiet 6 (by unfold ltN;decide))
    have h8 : q 0=q 8 := Eq.trans h0 (quiet 7 (by unfold ltN;decide))
    have h9 : q 0=q 9 := Eq.trans h0 (quiet 8 (by unfold ltN;decide))
    have h10 : q 0=q 10 := Eq.trans h0 (quiet 9 (by unfold ltN;decide))
    have h11 : q 0=q 11 := Eq.trans h0 (quiet 10 (by unfold ltN;decide))
    have h12 : q 0=q 12 := Eq.trans h0 (quiet 11 (by unfold ltN;decide))
    have h13 : q 0=q 13 := Eq.trans h0 (quiet 12 (by unfold ltN;decide))
    have h14 : q 0=q 14 := Eq.trans h0 (quiet 13 (by unfold ltN;decide))
    have h15 : q 0=q 15 := Eq.trans h0 (quiet 14 (by unfold ltN;decide))
    have h16 : q 0=q 16 := Eq.trans h0 (quiet 15 (by unfold ltN;decide))
    intro k hk
    cases k with | zero => exact h0 | succ k =>
     cases k with | zero => exact h1 | succ k =>
      cases k with | zero => exact h2 | succ k =>
       cases k with | zero => exact h3 | succ k =>
        cases k with | zero => exact h4 | succ k =>
         cases k with | zero => exact h5 | succ k =>
          cases k with | zero => exact h6 | succ k =>
           cases k with | zero => exact h7 | succ k =>
            cases k with | zero => exact h8 | succ k =>
             cases k with | zero => exact h9 | succ k =>
              cases k with | zero => exact h10 | succ k =>
               cases k with | zero => exact h11 | succ k =>
                cases k with | zero => exact h12 | succ k =>
                 cases k with | zero => exact h13 | succ k =>
                  cases k with | zero => exact h14 | succ k =>
                   cases k with | zero => exact h15 | succ k =>
                    cases k with | zero => exact h16 | succ k =>
                     omega
  exact fun x y hx hy => Eq.trans (Eq.symm (root _ hx)) (root _ hy)

-- Split. Admit this turn word and its complement at every input.
private def a1 (k : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 15][k]?.getD 0
private def b1 (k : Nat) : Nat := [1, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 4, 5, 6, 7, 5, 6, 7, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 16, 10, 11, 12, 13, 14, 15, 16, 11, 12, 13, 14, 15, 16, 12, 13, 14, 15, 16, 13, 14, 15, 16, 14, 15, 16, 15, 16, 16][k]?.getD 0
private def word1 (k : Nat) : Bool := [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true][k]?.getD false
example (n : Nat) (hn : 3 ≤ n) : both (Checked n 17 64 a1 b1 (Phases word1)) (deny (Protected n 17 allOn (Phases word1))) := by
  have fit : FitsDates 17 64 a1 b1 := by
    intro k hk; change k<64 at hk
    iterate 64
      cases k
      case zero => exact ⟨by unfold ltN; decide, by unfold ltN; decide⟩
      rename_i k
    omega
  have same : Quiet 64 a1 b1 word1 := by
    intro k hk; change k<64 at hk
    iterate 64
      cases k
      case zero => rfl
      rename_i k
    omega
  exact witness_law n 17 64 a1 b1 word1 hn fit same
    ⟨0,8,by unfold ltN;decide,by unfold ltN;decide,fun e => Bool.noConfusion (show false=true from e)⟩

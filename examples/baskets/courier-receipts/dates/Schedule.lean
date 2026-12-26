import Calendar
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar

-- Connected. Prove every color equals the root using only the returned tree.
def a0 (k : Nat) : Nat := [0, 0, 1][k]?.getD 0
def b0 (k : Nat) : Nat := [1, 2, 2][k]?.getD 0
theorem scheduleReceipt (n : Nat) (hn : 3 ≤ n) : Enough n 3 3 a0 b0 := by
  have fit : FitsDates 3 3 a0 b0 := by
    intro k hk; change k<3 at hk
    iterate 3
      cases k
      case zero => exact ⟨by unfold ltN; decide, by unfold ltN; decide⟩
      rename_i k
    omega
  apply escalate_law n 3 3 a0 b0 hn (by unfold leN two;decide) fit
  intro q quiet
  have root : ∀ k,k<3 → q 0=q k := by
    have h0 : q 0=q 0 := rfl
    have h1 : q 0=q 1 := Eq.trans h0 (quiet 0 (by unfold ltN;decide))
    have h2 : q 0=q 2 := Eq.trans h0 (quiet 1 (by unfold ltN;decide))
    intro k hk
    cases k with | zero => exact h0 | succ k =>
     cases k with | zero => exact h1 | succ k =>
      cases k with | zero => exact h2 | succ k =>
       omega
  exact fun x y hx hy => Eq.trans (Eq.symm (root _ hx)) (root _ hy)

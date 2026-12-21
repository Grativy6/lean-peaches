import Lever

/- The only numerical input is the first payment. Every later
   observable is forced by the rule and the clock law. -/
noncomputable section
namespace LeverUnique
open Pattern Lever Flow
variable {n j : ℕ} {w v : Rates} {x : ℝ}

theorem display {j} (a : ∀ r, r≤j → w j r=v j r) : see w j=see v j := by
  funext r f
  by_cases g : r≤j
  · simp [see,cell,g,a r g]
  simp [see,g]

theorem step (a : Runs n x w) (b : Runs n x v)
    (past : ∀ k, k≤j → ∀ r, r≤k → w k r=v k r) :
    w (j+1) (j+1)=v (j+1) (j+1) := by
  by_cases first : j=0
  · subst j; exact a.initial.trans b.initial.symm
  have p := display (past _ le_rfl)
  rcases lt_or_ge j n with l|l
  · rw [a.before j (by omega) l,b.before j (by omega) l,p]
  rw [a.later j l,b.later j l,p,display (past _ l)]

theorem forced (a : Runs n x w) (b : Runs n x v) (j r : ℕ) (l : r≤j) :
    w j r=v j r := by
  induction j using Nat.strong_induction_on generalizing r with
  | ind j ih =>
    cases j with
    | zero =>
      have t : r=0 := by omega
      rw [t,a.legal.start,b.legal.start]
    | succ k =>
      have q := step (j:=k) a b (fun _ g i u => ih _ (by omega) i u)
      rcases eq_or_lt_of_le l with e|e
      · rwa [e]
      have y := ih k (Nat.lt_succ_self _) r (by omega)
      rw [Flow.split a.legal k _ (by omega),Flow.split b.legal k _ (by omega),q] at y
      exact add_right_cancel y

end LeverUnique

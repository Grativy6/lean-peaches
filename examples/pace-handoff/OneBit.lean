import PaceSwitch

/- No stored copy of the earlier table is needed on a run. The
   live reader gets the public table and one phase bit. After the
   payment source empties, either switch position pays zero. -/
noncomputable section
namespace OneBit
open Pattern Flow PaceTrial Lever LeverMotion LeverUnique PaceSwitch

def payout (paid : ℝ) (passed : Bool) (L : Table) :=
  if switch passed L then paid else paid/2

def flag (n j : ℕ) := decide (n<j)

variable {w : Rates} {x : ℝ} {n t j : ℕ} {L : Table}

theorem update (n j : ℕ) : flag n (j+1)=(flag n j || decide (j=n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [flag,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem finite (w : Rates) (j : ℕ) : ∃ L, fits (see w j) L := by
  apply every _ j
  intro r f _ g
  by_cases v : r≤j
  · refine ⟨?_,v⟩
    by_contra! p
    simp [see,v,cell,absent p] at g
  simp [see,v] at g

theorem payment (p : 1≤n) (a : 0<x) (b : 2*x≤1)
    (u : first n t) (w0 : Runs n x w) (pos : 1≤j) (q : fits (see w j) L) :
    w (j+1) (j+1) = payout (see w j 1 1) (flag n j) L := by
  rcases lt_or_ge j n with e|e
  · rw [w0.before j pos e]
    simp [payout,switch,flag,show ¬n<j by omega]
  rw [w0.later j e]
  have f := forced w0 (forward a b p u)
  by_cases past : j≤t
  · have pop (s : ℕ) (v : s≤t) : populated w s := by
      intro r l
      rw [f s r l]
      exact active a b v r l
    have now := pop _ past
    have h := check q ((latest now pos).mpr rfl) (flag n j)
    have eq : fire (see w n) (see w j) ↔ switch (flag n j) L=true := by
      rw [h,flag,decide_eq_true_eq,fire,fresh (pop n (e.trans past)) now]
      exact and_congr_right (fun _ =>
        ⟨fun ⟨s,h,g⟩ => (latest now pos).mp h ▸ g, fun y => ⟨j,(latest now pos).mpr rfl,y⟩⟩)
    simp only [release,payout,eq]
  have m := Pace.available.mp u.1
  rw [release,payout,one w pos,f j _ pos,late x (by omega) (by decide) (by omega)]
  simp

end OneBit

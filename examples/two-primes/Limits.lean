import Change

/-! Exhaust the three signs and two observations, including silence.
Every possible history has entered by a finite cost. Different cost cuts
control whether a particular endpoint can still be determined. -/
namespace PrimeWorkshop.Change
open CleanPeaches.FirstDifferent TwoVisits

def controls : List (Option Bool) := [none,green,seven]
def signs : List Bool := [true,false]
def readings : List Reading :=
  (signs.product (signs.product signs)).product (controls.product controls)

theorem complete (o : Reading) : o ∈ readings := by
  have c (x : Option Bool) : x ∈ controls := by
    rcases x with _|(_|_) <;> decide
  have s (x : Bool) : x ∈ signs := by cases x <;> decide
  obtain ⟨⟨x,y,z⟩,k,l⟩ := o
  simp [readings,c,s]

def finished (value : Path → ℕ) (bound : ℕ) (o : Reading) : Bool :=
  match keep change value (paths o) with
  | [] => true
  | [u,v] => decide (change u ≤ change v ∧ change v ≤ bound ∧ value u ≠ value v)
  | _ => false

set_option maxHeartbeats 18000000 in
theorem limits : readings.all (finished Prod.snd 43) ∧ readings.all (finished Prod.fst 48) := by
  decide +kernel

theorem full {value : Path → ℕ} {b bound : ℕ}
    (cut : readings.all (finished value bound)) (lo : bound ≤ b)
    (o : Reading) (a : ℕ) : ¬resolves change value (paths o) b a := by
  have k := List.all_eq_true.mp cut o (complete o)
  unfold finished at k
  split at k
  · rename_i h
    have keepEq := (equivalent_iff _ _ _ _).mp (preserves change value (paths o))
    rw [←keepEq.2 b a,h]
    simp [resolves,has]
  · rename_i u v h
    obtain ⟨le,hv,ne⟩ := of_decide_eq_true k
    rw [(window change value h le ne b).2 a]
    exact fun e => (not_lt.mpr (hv.trans lo)) e.2.1
  · contradiction

theorem now30 (b v : ℕ) :
    resolves change Prod.snd (paths (both 30)) b v ↔ b < 35 ∧ v = 30 := by
  simpa [last,change] using (window change Prod.snd at30.1 (by decide) (by decide) b).2 v

theorem then30 (b v : ℕ) :
    resolves change Prod.fst (paths (both 30)) b v ↔ b < 9 ∧ v = 30 := by
  simpa [start,change] using (window change Prod.fst at30.2 (by decide) (by decide) b).2 v

theorem then43 :
    start (both 43) = [(43,43),(74,43)] := by decide +kernel

theorem finalCurrent (b : ℕ) :
    (∃ o a, resolves change Prod.snd (paths o) b a) ↔ b < 43 := by
  constructor
  · rintro ⟨o,a,h⟩
    exact lt_of_not_ge fun le => full limits.1 le o a h
  · intro h
    by_cases low : b < 35
    · exact ⟨_,_,(now30 b 30).mpr ⟨low,rfl⟩⟩
    refine ⟨_,50,((window change Prod.snd long.1 (by decide) (by decide) b).2 50).mpr ?_⟩
    simp [change]
    omega

theorem finalPast (b : ℕ) :
    (∃ o a, resolves change Prod.fst (paths o) b a) ↔ b < 48 := by
  constructor
  · rintro ⟨o,a,h⟩
    exact lt_of_not_ge fun le => full limits.2 le o a h
  · intro h
    by_cases low : b < 21
    · refine ⟨_,43,((window change Prod.fst then43 (by decide) (by decide) b).2 43).mpr ?_⟩
      simp [change]
      omega
    refine ⟨_,29,((window change Prod.fst long.2 (by decide) (by decide) b).2 29).mpr ?_⟩
    simp [change]
    omega

end PrimeWorkshop.Change

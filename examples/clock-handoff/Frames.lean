import Negative

/- Re-reading the terminal word from another *change* and making
   the whole probability law stationary under arbitrary rotations
   are different requests. -/
noncomputable section
namespace Frames
open RingJob Slice Pattern Flow Negative TwoEnds StayOpen
open scoped Fin.NatCast
variable {v : Rates} {h t : ℕ} [NeZero h]

def neutral (v : Rates) (h : ℕ) [NeZero h] :=
  ∀ x : Word h, ∀ s, weight v (move x s) = weight v x

theorem valid_starts (v : Rates) (x : Word h) (p : marked x) (s) (l : x s=true) :
    weight v (move x s) = weight v x := by
  rw [weight,weight,(ends_on_change _).mpr (moved p l).1,(ends_on_change _).mpr p.1]

theorem singleton_gap {i} (p : 0<i) (q : i<h) :
    date (mask ({⟨i,q⟩} : Finset (Fin h))) = i := by
  have ne : (0 : Fin h) ≠ ⟨i,q⟩ := by
    intro e
    have v := congrArg Fin.val e
    rw [Fin.val_zero] at v
    exact (Nat.ne_of_lt p) v
  rw [date,recorded]
  simp [mask,ne]

theorem neutral_iff (v : Rates) (h : ℕ) [NeZero h] :
    neutral v h ↔ ∀ i, 0<i → i≤h → v h i=v h h := by
  constructor
  · intro g i p l
    by_cases e : i=h
    · rw [e]
    let y : Fin h := ⟨i,by omega⟩
    have r := g (mask {y}) y
    have z : move (mask {y}) y 0=true := by simp [move,mask]
    rw [weight,weight,(ends_on_change _).mpr z,singleton_gap p] at r
    exact r.symm
  intro g x s
  by_cases e : date x=0
  · have p : date (move x s)=0 := zero.mpr (fun i => zero.mp e _)
    rw [weight,weight,p,e]
  have u : date (move x s)≠0 := by
    intro r
    apply e
    apply zero.mpr
    intro i
    have := zero.mp r (i-s)
    simpa [move] using this
  exact (g _ (by omega : 0<date (move x s)) (time _)).trans
    (g _ (by omega : 0<date x) (time _)).symm

theorem positive_all {D} (p : present v t D) (g : neutral v (t+1)) :
    full v (t+1) := by
  intro r l
  by_cases e : r=0
  · subst r;exact p.2.2.1
  rw [(neutral_iff _ _).mp g _ (by omega) l]
  exact p.2.2.2

theorem cost {D} (p : present v t D) (g : neutral v (t+1)) : 2^(t+1) ≤ D :=
  least p (positive_all p g)

theorem realized (t : ℕ) :
    ∃ w, present w t (2^(t+1)) ∧ neutral w (t+1) ∧ possible w (t+1) :=
  ⟨fun n _ => fair n,fair_table t,fun _ _ => rfl,⟨_,le_rfl,pos _⟩⟩

theorem paid {D} (p : present v t D) (g : neutral v (t+1))
    (eq : D=2^(t+1)) (i : ℕ) (l : i≤t+1) : v (t+1) i=fair (t+1) := by
  subst D
  exact rigid p (positive_all p g) i l

/-- Full rotation symmetry one gap later forces the next amount.
    A positive final change cannot be followed by permanent silence. -/
theorem recurrence (p : Law v) (g : neutral v (t+2)) :
    v (t+1) (t+1)=2*v (t+2) (t+2) := by
  have e := Flow.split p (t+1) (t+1) le_rfl
  rw [(neutral_iff _ _).mp g (t+1) (by omega) (by omega)] at e
  linarith

theorem incompatible (p : Law v) (s : ClosingRule.stops v (t+1)) :
    ¬neutral v (t+2) := by
  intro g
  have e := recurrence p g
  have z := s.2.2 (t+1) le_rfl
  have l := s.2.1
  rw [z] at e
  linarith

end Frames

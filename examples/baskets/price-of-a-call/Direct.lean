import Frontier
namespace Calls
open Parcel RunNames Retired

def fortyThree := 43
def readsEnough {T : Type} (P Q : List T → Prop) (m slots : Nat) (view : Seen) :=
  ∀ good other, Fits (m+1) slots good → Fits (m+1) slots other →
    (∀ i, i≤m → view i=true → good i=other i) → knows P Q m good → knows P Q m other

def VisibleLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allSeen (fun view =>
   implies (leN (plusC a b) m)
     (iffP (readsEnough P Q m (Spaces m a b) view)
       (allN (fun i => implies (leN i m) (eqB (view i) lit)))))))

def PriceLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun c =>
    implies (leN (plusC a b) m)
      (iffP (someSeen (fun view => both (readsEnough P Q m (Spaces m a b) view)
                                      (leN (count (successor m) view) c)))
           (leN (successor m) c)))))

def DirectLaw : Prop :=
allN (fun c =>
   iffP (someSeen (fun view => both (readsEnough reserve reserve fortyTwo fourteen view)
                                     (leN (count fortyThree view) c)))
        (leN fortyThree c))

def BlankMarksLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun slots =>
  implies (ltN m (plusC a b)) (readsEnough P Q m slots empty))))

theorem visible_law : VisibleLaw := by
  intro T P Q a b p u m view room
  change a+b≤m at room
  have pos := p.1
  constructor
  · intro exactRead i limit
    change i≤m at limit
    change view i=true
    by_cases e : view i=true
    · exact e
    let j := if i=a then 0 else a
    have le : j≤m := by unfold j;split <;> omega
    have ne : i≠j := by unfold j;split <;> omega
    let base := Cell m a b
    let bad := fun k => base (redirect i j k)
    obtain ⟨fit,ok⟩ := rank_law _ _ _ _ _ p u m
    have also : knows P Q m bad := by
      apply exactRead base bad fit _ _ ok
      · intro k h
        apply fit
        change k<m+1 at h
        change redirect i j k<m+1
        unfold redirect;split <;> omega
      · intro k _ h
        have out : k≠i := by intro z;subst k;contradiction
        simp [bad,redirect,out]
    have same : bad i=bad j := by simp [bad,redirect,ne.symm]
    have required := (tag_law _ _ _ _ _ p u m bad).mp also
    have key : Band m a b a := ⟨Nat.le_refl _,room⟩
    by_cases h : i=a
    · subst i
      exact (ne (required a j key le same)).elim
    · have ja : j=a := ite_eq_right h
      exact (ne ((required j i (by rw [ja];exact key) limit same.symm).symm)).elim
  · intro allRead x y _ _ agree good
    apply (tag_law _ _ _ _ _ p u m _).mpr
    intro i j live cap eq
    have bound : i+b≤m := live.2
    apply (tag_law _ _ _ _ _ p u m x).mp good i j live cap
    exact (agree i (by omega) (allRead i (show i≤m by omega))).trans
      (Eq.trans eq (agree j cap (allRead j cap)).symm)

theorem full_count (n : Nat) (view : Seen) (h : ∀ i,i<n → view i=true) : count n view=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,ih (fun _ l => h _ (Nat.lt_succ_of_lt l)),h n (Nat.lt_succ_self _)]
    rfl

theorem price_law : PriceLaw := by
  intro T P Q a b p u m c room
  have eq := fun view => visible_law _ _ _ _ _ p u m view room
  constructor
  · rintro ⟨v,reads,limit⟩
    have e := full_count (m+1) v (fun i h => (eq v).mp reads i (Nat.le_of_lt_succ h))
    exact Nat.le_trans (Nat.le_of_eq e.symm) limit
  · intro h
    exact ⟨fun _ => true,(eq _).mpr (fun _ _ => rfl),
      Nat.le_trans (Nat.le_of_eq (full_count (m+1) _ (fun _ _ => rfl))) h⟩

theorem direct_law : DirectLaw := fun c =>
  price_law _ _ _ _ _ fixed_law fixed_law 42 c (show 15+15≤42 by decide)

theorem blank_marks_law : BlankMarksLaw := by
  intro T P Q a b p u m slots small _ other _ _ _ _
  apply (tag_law _ _ _ _ _ p u m other).mpr
  intro i j active _ _
  have x : a≤i := active.1
  have y : i+b≤m := active.2
  change m<a+b at small
  omega
end Calls

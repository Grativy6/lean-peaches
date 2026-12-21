import Arrival
import StayOpen

/- What does it cost to erase the date *after* arrival?
   It first becomes possible at twice the ordinary moving population.
   The cheaper minimum permits no such loss. -/
noncomputable section
namespace DateCost
open Pattern Hidden Arrival TwoEnds Flow
variable {w : Rates} {n k m D : ℕ}

theorem frozen (a : present w (n+1) (capacity (n+1))) (l : n+2≤k)
    (c : ¬Nat.Prime (n+2)) :
    possible k m n w (capacity (n+1)) ↔ (n+2)%2=1 ∧ m<(n+2).minFac := by
  have stay := Endpoints.forever a (by omega) l _ le_rfl
  rw [after_last a c l,stay]
  simp only [a.2.2.2.ne',false_and,or_false]

theorem lost (a : present w (n+1) D) (l : n+2≤k) (c : ¬Nat.Prime (n+2))
    (bad : possible k (n+2).minFac n w D) :
    w k (n+2)=0 ∧ 2^(n+2)≤D := by
  have v := ((after_last a c l).mp bad).2
  have erased := (v.resolve_left (lt_irrefl _)).1
  have live : StayOpen.possible w (n+2) := by
    by_contra no
    have fixed : ∀ t, n+2≤t → w t (n+2)=w (n+2) (n+2) := by
      intro t j
      induction j with
      | refl => rfl
      | @step t j ih =>
        have q : w (t+1) (t+1)=0 := by
          apply le_antisymm _ (a.1.nonneg _ _ le_rfl)
          exact le_of_not_gt (fun u => no ⟨t,j,u⟩)
        rw [Flow.split a.1 t _ j,q,add_zero] at ih
        exact ih
    exact a.2.2.2.ne' ((fixed _ l).symm.trans erased)
  exact ⟨erased,StayOpen.least a (StayOpen.necessary a.1 live)⟩

theorem simultaneous (n : ℕ) :
    present (Settlement.stop (n+3)) (n+1) (2^(n+2)) := by
  have early (r : ℕ) : Settlement.stop (n+3) (n+2) r=fair (n+2) :=
    ite_eq_left (by omega : n+2<n+3)
  refine ⟨Settlement.legal _,⟨by positivity,?_⟩,?_,?_⟩
  · intro r _
    exact ⟨1,by rw [early];simpa using Flow.inverse (n+2)⟩
  · rw [early];exact pos _
  rw [early];exact pos _

theorem sharp (l : n+2<k) (c : ¬Nat.Prime (n+2)) (odd : (n+2)%2=1) :
    ∃ u v, present u (n+1) (2^(n+2)) ∧ present v (n+1) (2^(n+2)) ∧
    (∀ j, j≤n+2 → ∀ r, u j r=v j r) ∧
    possible k (n+2).minFac n u (2^(n+2)) ∧ ¬possible k (n+2).minFac n v (2^(n+2)) := by
  let u := Settlement.stop (n+3)
  let v : Rates := fun t _ => fair t
  have a := simultaneous n
  have h := StayOpen.fair_table (n+1)
  refine ⟨u,v,a,h,fun j e _ => ite_eq_left (by omega : j<n+3),?_,?_⟩
  · apply (after_last a c l.le).mpr
    exact ⟨odd,Or.inr ⟨by simp [Settlement.stop,show ¬k<n+3 by omega],rfl⟩⟩
  intro bad
  exact (pos k).ne' (lost h l.le c bad).1

theorem three : (19+2).minFac=3 := by
  have l := (Nat.minFac_prime (by decide : 19+2≠1)).two_le
  have u := Nat.minFac_le_of_dvd (by decide : 2≤3) (by decide : 3∣(19+2))
  have d := Nat.minFac_dvd (19+2)
  by_contra! e
  have eq : Nat.minFac (19+2)=2 := by omega
  rw [eq] at d
  exact (by decide : ¬2∣(19+2)) d

theorem twenty_one (a : present w 20 (capacity 20)) :
    ¬possible 20 2 19 w (capacity 20) ∧
    ∀ j, 21≤j → possible j 2 19 w (capacity 20) ∧ ¬possible j 3 19 w (capacity 20) := by
  have c : ¬Nat.Prime (19+2) := by decide
  constructor
  · rw [before_last a c (by decide),three]
    decide
  intro j l
  rw [frozen a l c,frozen a l c,three]
  decide

end DateCost

import Schedule

/-! Irreversible commitments on Pascal row 4566.
This client uses the existing prime-handle definitions and witnesses. -/
namespace PrimeWorkshop.Handle
open Frontier

variable {D X : Roster} {k p : ℕ}

theorem enlarge {E : Roster} (ok : serves 4566 k D) (more : D ⊆ E) :
    serves 4566 k E := by
  intro I hi bad
  obtain ⟨q,hq,pr,d⟩ := ok I hi bad
  exact ⟨q,more hq,pr,d⟩

/-- This test on names works for any roster, even a nonminimum one. -/
theorem serves_four : serves 4566 4 D ↔
    nine.toFinset ⊆ D ∧ ∃ q ∈ names, q ∈ D := by
  constructor
  · intro ok
    have ne : value 4566 large ≠ 1 := by rw [actual4566.1]; decide +kernel
    obtain ⟨q,mem,pr,d⟩ := ok large (by unfold valid inside;decide) ne
    rw [actual4566.1] at d
    exact ⟨force4 ok,q,member_prime pr names primes d,mem⟩
  rintro ⟨sub,q,hq,mem⟩
  exact enlarge (atFour q hq) (Finset.insert_subset mem sub)

theorem serves_five : serves 4566 5 D ↔ ten ⊆ D := by
  constructor
  · intro ok
    have hit : value 4566 (6::large) = 4561 := by rw [actual]; decide +kernel
    obtain ⟨q,mem,pr,d⟩ := ok (6::large) (by unfold valid inside;decide)
      (by rw [hit];decide)
    rw [hit] at d
    have same := (Nat.prime_dvd_prime_iff_eq pr long.1).mp d
    exact Finset.insert_subset (same ▸ mem) (force4 (reduce (by decide) ok))
  exact enlarge atFive

theorem serves_later (h : 6 ≤ k) : serves 4566 k D ↔ pool.toFinset ⊆ D :=
  ⟨fun ok => force6 (reduce h ok),enlarge (whole k)⟩

/-- Add 4561 only if the existing commitment lacks a usable tenth name. -/
def fourth (X : Roster) : Roster :=
  if ∃ q ∈ names, q ∈ X then nine.toFinset ∪ X else ten ∪ X

theorem fourth_spec (X : Roster) :
    serves 4566 4 (fourth X) ∧ nine.toFinset ∪ X ⊆ fourth X ∧
    fourth X ⊆ ten ∪ X := by
  have nineTen : nine.toFinset ⊆ ten := by decide
  have sub : nine.toFinset ∪ X ⊆ ten ∪ X :=
    Finset.union_subset_union nineTen (Finset.Subset.refl _)
  unfold fourth
  split
  · rename_i yes
    obtain ⟨q,hq,mem⟩ := yes
    exact ⟨serves_four.mpr ⟨Finset.subset_union_left,q,hq,Finset.mem_union_right _ mem⟩,
      Finset.Subset.refl _,sub⟩
  exact ⟨enlarge (reduce (by decide) atFive) Finset.subset_union_left,sub,Finset.Subset.refl _⟩

theorem fourth_le (ok : serves 4566 4 D) (kept : X ⊆ D) : (fourth X).card ≤ D.card := by
  have sub := Finset.union_subset (force4 ok) kept
  unfold fourth
  split
  · exact Finset.card_le_card sub
  · rename_i none
    obtain ⟨q,hq,mem⟩ := (serves_four.mp ok).2
    have outside : ∀ r ∈ names, r ∉ nine.toFinset := by decide +kernel
    have fresh : q ∉ nine.toFinset ∪ X := fun h =>
      (Finset.mem_union.mp h).elim (outside _ hq) (fun x => none ⟨q,hq,x⟩)
    have low := Finset.card_le_card (Finset.insert_subset mem sub)
    rw [Finset.card_insert_of_notMem fresh] at low
    rw [ten,Finset.insert_union]
    exact (Finset.card_insert_le ..).trans low

/-- X must be present by four. No specific list is stipulated before then. -/
def due (X : Roster) (A : ℕ → Roster) : Prop :=
  Monotone A ∧ (∀ k, serves 4566 k (A k)) ∧ X ⊆ A 4

def withNames (X : Roster) (early : Bool) (k : ℕ) : Roster :=
  if k < 4 then plan early k else if k = 4 then fourth X
  else if k = 5 then ten ∪ X else pool.toFinset ∪ X

theorem delivered (X : Roster) (e : Bool) : due X (withNames X e) := by
  obtain ⟨works,inc,sub⟩ := fourth_spec X
  refine ⟨monotone_nat_of_le_succ ?_,?_,?_⟩
  · intro k
    by_cases lt : k < 3
    · simpa only [withNames,ite_eq_left (show k < 4 by omega),
        ite_eq_left (show k+1 < 4 by omega)] using
        (run e).1 (Nat.le_succ k)
    by_cases large : 6 ≤ k
    · simp [withNames,show ¬k < 4 by omega,show ¬k+1 < 4 by omega,
        show k ≠ 4 by omega,show k+1 ≠ 4 by omega,
        show k ≠ 5 by omega,show k+1 ≠ 5 by omega]
    have lower : 3 ≤ k := by omega
    interval_cases k
    · have first : plan e 3 ⊆ nine.toFinset := by cases e <;> decide
      exact first.trans (Finset.subset_union_left.trans inc)
    · exact sub
    · exact Finset.union_subset_union (show ten ⊆ pool.toFinset by decide)
        (Finset.Subset.refl X)
  · intro k
    unfold withNames
    split
    · exact (run e).2 k
    split
    · rename_i eq
      subst k
      exact works
    split
    · rename_i eq
      subst k
      exact enlarge atFive Finset.subset_union_left
    exact enlarge (whole k) Finset.subset_union_left
  · exact Finset.subset_union_right.trans inc

theorem least_tail {A : ℕ → Roster} (ok : due X A) (k : ℕ) (lo : 5 ≤ k) :
    withNames X false k ⊆ A k := by
  have keep := ok.2.2.trans (ok.1 (show 4 ≤ k by omega))
  by_cases eq : k = 5
  · subst k
    exact Finset.union_subset (serves_five.mp (ok.2.1 5)) keep
  simp only [withNames,ite_eq_right (show ¬k < 4 by omega),
    ite_eq_right (show k ≠ 4 by omega),ite_eq_right eq]
  exact Finset.union_subset ((serves_later (by omega)).mp (ok.2.1 k)) keep

/-- Every feasible schedule is matched or beaten at every budget
by the same one of two explicit schedules. -/
theorem dominates {A : ℕ → Roster} (ok : due X A) :
    ∃ e : Bool, ∀ k, (withNames X e k).card ≤ (A k).card := by
  have extra : ∃ e : Bool,
      cost (if e then 2 else 3) + 1 ≤ (A (if e then 2 else 3)).card := by
    rcases broken _ _ (ok.2.1 2) (ok.2.1 3) (ok.1 (by decide : 2 ≤ 3)) with first|second
    · exact ⟨true,first⟩
    · exact ⟨false,second⟩
  obtain ⟨e,paid⟩ := extra
  refine ⟨e,fun k => ?_⟩
  by_cases lt : k < 4
  · rw [withNames,ite_eq_left lt,payment]
    by_cases eq : k = (if e then 2 else 3)
    · rw [ite_eq_left eq,eq]
      exact paid
    rw [ite_eq_right eq,add_zero]
    exact low (ok.2.1 k)
  by_cases eq : k = 4
  · subst k
    exact fourth_le (ok.2.1 4) ok.2.2
  have same : withNames X e k = withNames X false k := by
    simp only [withNames,ite_eq_right lt]
  rw [same]
  exact Finset.card_le_card (least_tail ok k (by omega))

theorem all_caps (X : Roster) (cap : ℕ → ℕ) :
    (∃ A, due X A ∧ ∀ k, (A k).card ≤ cap k) ↔
    ∃ e : Bool, ∀ k, (withNames X e k).card ≤ cap k := by
  constructor
  · rintro ⟨A,ok,fits⟩
    obtain ⟨e,le⟩ := dominates ok
    exact ⟨e,fun k => (le k).trans (fits k)⟩
  rintro ⟨e,fits⟩
  exact ⟨_,delivered X e,fits⟩

/-- If the tenth name is fixed, the only permanent extra charge
is one place precisely when this name is different from 4561. -/
theorem named_bill (hp : p ∈ names) (e : Bool) (k : ℕ) :
    (withNames {p} e k).card = cost k +
      (if k = (if e then 2 else 3) then 1 else 0) +
      (if 5 ≤ k ∧ p ≠ 4561 then 1 else 0) := by
  by_cases lt : k < 4
  · rw [withNames,ite_eq_left lt,payment,ite_eq_right (show ¬(5 ≤ k ∧ p ≠ 4561) by omega),add_zero]
  rw [ite_eq_right (show k ≠ (if e then 2 else 3) by split <;> omega),add_zero]
  by_cases eq : k = 4
  · subst k
    rw [withNames,ite_eq_right lt,ite_eq_left rfl, fourth,
      ite_eq_left (show ∃ q ∈ names, q ∈ ({p} : Roster) from ⟨p,hp,by simp⟩)]
    have four : ∀ q ∈ names, (nine.toFinset ∪ {q}).card = cost 4 := by decide +kernel
    rw [four p hp,ite_eq_right (by omega),add_zero]
  by_cases f : k = 5
  · subst k
    have five : ∀ q ∈ names, (ten ∪ {q}).card =
        cost 5 + if 5 ≤ 5 ∧ q ≠ 4561 then 1 else 0 := by decide +kernel
    exact five p hp
  have large : 6 ≤ k := by omega
  rw [withNames,ite_eq_right lt,ite_eq_right eq,ite_eq_right f]
  have six : ∀ q ∈ names, (pool.toFinset ∪ {q}).card =
      11 + if q ≠ 4561 then 1 else 0 := by decide +kernel
  have price : cost k = 11 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [Nat.add_comm];rfl
  simp only [price,show 5 ≤ k by omega, true_and,six p hp]

theorem named_promises (hp : p ∈ names) (W : ℕ → Prop) :
    (∃ A, due {p} A ∧ A 4 = insert p nine.toFinset ∧
      ∀ k, W k → (A k).card = cost k) ↔
    ¬(W 2 ∧ W 3) ∧ (p = 4561 ∨ ∀ k, 5 ≤ k → ¬W k) := by
  constructor
  · rintro ⟨A,ok,_,cheap⟩
    have first := (can_keep W).mp ⟨A,ok.1,ok.2.1,cheap⟩
    obtain ⟨e,le⟩ := dominates ok
    refine ⟨first,or_iff_not_imp_left.mpr (fun diff k hi wk => ?_)⟩
    have x := le k
    rw [named_bill hp,cheap k wk,ite_eq_left (And.intro hi diff)] at x
    omega
  rintro ⟨early,late⟩
  have choose : ∃ e : Bool, ¬W (if e then 2 else 3) := by
    by_cases h : W 2
    · exact ⟨false,fun w => early ⟨h,w⟩⟩
    exact ⟨true,h⟩
  obtain ⟨e,no⟩ := choose
  refine ⟨_,delivered {p} e,?_,?_⟩
  · change fourth {p} = _
    rw [fourth,ite_eq_left (show ∃ q ∈ names, q ∈ ({p} : Roster) from ⟨p,hp,by simp⟩)]
    ext; simp
  · intro k wk
    have ne : k ≠ (if e then 2 else 3) := fun eq => no (eq ▸ wk)
    have allowed : ¬(5 ≤ k ∧ p ≠ 4561) :=
      fun h => late.elim h.2 (fun rest => rest k h.1 wk)
    rw [named_bill hp,ite_eq_right ne,ite_eq_right allowed,add_zero,add_zero]

#print axioms serves_four
#print axioms least_tail
#print axioms all_caps
#print axioms named_bill
#print axioms named_promises
end PrimeWorkshop.Handle

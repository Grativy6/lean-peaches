import MissingSlot

/-! Exact prices and unrestricted choices at the break and at the flat step. -/
namespace PrimeWorkshop.Handle
open Frontier

def tests3 : List (ℕ × List ℕ) :=
  [(761,[1,84]),(2,[1,3,761]),(3,[1,2,761]),(11,[2,84,761]),(83,[2,165,761])]
def tests4 := tests3 ++ [(5,[2,3,1522,1827]),(7,[3,4,166,2283]),
  (13,[4,56,84,2283]),(163,[3,452,761,2158])]
def tests6 := tests4 ++ [(4561,6::large),(2281,[5,150,165,2200,761,2158])]
def obstacle := [[2283,84,11],[2283,84,56],[2283,84,67],[2283,84,1650],[2283,84,143]]

set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

variable {D : Roster}

theorem force3 (ok : serves 4566 3 D) : base.toFinset ⊆ D := by
  rw [show base.toFinset = (tests3.map Prod.fst).toFinset by decide]
  exact force ok (by unfold forced Growth.legal;decide +kernel)

theorem force4 (ok : serves 4566 4 D) : nine.toFinset ⊆ D := by
  rw [show nine.toFinset = (tests4.map Prod.fst).toFinset by decide]
  exact force ok (by unfold forced Growth.legal;decide +kernel)

theorem force6 (ok : serves 4566 6 D) : pool.toFinset ⊆ D := by
  rw [show pool.toFinset = (tests6.map Prod.fst).toFinset by decide]
  apply force ok
  intro t h
  have small : t.1 ∈ pool := (by decide : ∀ z ∈ tests6, z.1 ∈ pool) t h
  have rest : ∀ z ∈ tests6, Growth.legal 4566 6 z.2 ∧ Growth.panel 4566 z.2 ≠ 1 ∧
      Growth.panel 4566 z.2 ∣ z.1^2 := by unfold Growth.legal;decide +kernel
  exact ⟨labels _ small,rest _ h⟩

theorem low1 (ok : serves 4566 1 D) : 2 ≤ D.card := by
  by_contra! small
  let rs : List (List ℕ) := [[1],[2],[3],[761]]
  obtain ⟨p,_,pr,_,d⟩ := last_slot ok (Finset.empty_subset D) (R:=rs)
    (by simpa using (show D.card ≤ 1 from Nat.le_of_lt_succ small)) (by unfold rs;decide)
    (by unfold checks Growth.legal rs;decide +kernel)
  exact pr.not_dvd_one (by rw [show residual 4566 rs = 1 by unfold rs;decide +kernel] at d;exact d)

theorem only2 (ok : serves 4566 2 D) (le : D.card ≤ 3) : D = three := by
  have anchor : 761 ∈ D :=
    fixed (I:=[1,84]) ok (by unfold Growth.legal;decide)
      (by norm_num) (by decide +kernel) (by decide +kernel)
  obtain ⟨q,hq,prime,d⟩ := panel_answer (I:=[1,761]) ok
    (by unfold Growth.legal;decide) (by decide +kernel)
  rw [show Growth.panel 4566 [1,761] = 2*3 by decide +kernel] at d
  rcases prime.dvd_mul.mp d with two|three'
  · have eq := (Nat.prime_two.dvd_iff_eq prime.ne_one).mp two
    subst q
    have sub : ({2,761} : Finset ℕ) ⊆ D := Finset.insert_subset hq (Finset.singleton_subset_iff.mpr anchor)
    let rows := [[761,2],[2283,22],[2283,84]]
    obtain ⟨p,_,pr,_,dv⟩ := last_slot ok sub (R:=rows)
      (by exact le.trans (by decide)) (by unfold rows;decide)
      (by unfold checks Growth.legal rows;decide +kernel)
    rw [show residual 4566 rows = 1 by unfold rows;decide +kernel] at dv
    exact (pr.not_dvd_one dv).elim
  · have eq := (Nat.prime_three.dvd_iff_eq prime.ne_one).mp three'
    subst q
    have sub : ({3,761} : Finset ℕ) ⊆ D := Finset.insert_subset hq (Finset.singleton_subset_iff.mpr anchor)
    let rows := [[2283,3],[2283,84],[2283,165]]
    obtain ⟨p,_,pr,H,dv⟩ := last_slot ok sub (R:=rows)
      (by exact le.trans (by decide)) (by unfold rows;decide)
      (by unfold checks Growth.legal rows;decide +kernel)
    rw [show residual 4566 rows = 7 by unfold rows;decide +kernel] at dv
    rw [H,←((by norm_num : Nat.Prime 7).dvd_iff_eq pr.ne_one).mp dv]
    decide

theorem only3 (ok : serves 4566 3 D) (le : D.card ≤ 6) :
    D = six 13 ∨ D = six 4561 := by
  obtain ⟨p,_,pr,H,dv⟩ := last_slot ok (force3 ok) (R:=obstacle)
    (le.trans (by decide)) (by decide) (by unfold checks Growth.legal;decide +kernel)
  rw [show residual 4566 obstacle = 13*4561 by decide +kernel] at dv
  rw [H]
  rcases pr.dvd_mul.mp dv with a|b
  · rw [((by norm_num : Nat.Prime 13).dvd_iff_eq pr.ne_one).mp a]
    exact .inl rfl
  · rw [(long.1.dvd_iff_eq pr.ne_one).mp b]
    exact .inr rfl

theorem member_prime {p : ℕ} (pr : p.Prime) (xs : List ℕ)
    (all : ∀ q ∈ xs, Nat.Prime q) (d : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact (pr.not_dvd_one d).elim
  | cons q qs ih =>
    rw [List.prod_cons] at d
    obtain ⟨pq,others⟩ := List.forall_mem_cons.mp all
    rcases pr.dvd_mul.mp d with a|b
    · exact List.mem_cons.mpr (.inl ((pq.dvd_iff_eq pr.ne_one).mp a).symm)
    exact List.mem_cons_of_mem _ (ih others b)

theorem only4 (ok : serves 4566 4 D) (le : D.card ≤ 10) :
    ∃ p ∈ names, D = insert p nine.toFinset := by
  obtain ⟨p,_,pr,H,dv⟩ := last_slot ok (force4 ok) (R:=[large])
    (le.trans (by decide)) (by decide) (by unfold checks Growth.legal;decide +kernel)
  rw [show residual 4566 [large] = names.prod by decide +kernel] at dv
  exact ⟨p,member_prime pr names primes dv,H⟩

end PrimeWorkshop.Handle

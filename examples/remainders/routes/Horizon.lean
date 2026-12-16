import NineLists
import Mathlib.Data.Nat.Prime.Factorial

/-! The unrestricted tail of the row-210 price table. Every prime
that can be relevant is dominated by a member of the 13-prime list. -/
namespace PrimeWorkshop.Horizon
open FourColumns

def valid (n : ℕ) (I : List ℕ) := I.length ≤ n ∧ ∀ i ∈ I, 0 < i ∧ i < 210
def serves (n : ℕ) (D : Finset ℕ) :=
  ∀ I, valid n I → panel I ≠ 1 → ∃ p ∈ D, Nat.Prime p ∧ p ∣ panel I

def finalList : List ℕ := [2,3,5,7,11,13,19,23,29,41,67,103,199]
def thirteen := finalList.toFinset

theorem restrict {n m : ℕ} {D : Finset ℕ} (h : n ≤ m) (ok : serves m D) : serves n D :=
  fun I v => ok I ⟨v.1.trans h,v.2⟩

theorem force {n : ℕ} {D : Finset ℕ} (ok : serves n D) (I : List ℕ)
    (yes : valid n I) {p : ℕ} (prime : Nat.Prime p) (e : panel I = p) : p ∈ D := by
  obtain ⟨q,hq,pq,d⟩ := ok I yes (by rw [e];exact prime.ne_one)
  rw [e] at d
  exact ((prime.dvd_iff_eq pq.ne_one).mp d) ▸ hq

theorem common (p : ℕ) (I : List ℕ) :
    p ∣ panel I ↔ ∀ i ∈ I, p ∣ Nat.choose 210 i := by
  simp [panel,divisor,correct]

theorem bounded {p i : ℕ} (prime : Nat.Prime p) (le : i ≤ 210) (d : p ∣ Nat.choose 210 i) :
    p ≤ 210 := by
  apply prime.dvd_factorial.mp
  rw [← Nat.choose_mul_factorial_mul_factorial le]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem transfers : ∀ p : Fin 211, Nat.Prime p.val →
    ∃ q ∈ finalList, Nat.Prime q ∧ ∀ c ∈ columns, p.val ∣ c → q ∣ c := by
  decide +kernel

theorem always (n : ℕ) : serves n thirteen := by
  intro I legalI bad
  obtain ⟨p,prime,d⟩ := Nat.exists_prime_and_dvd bad
  have dv := (common ..).mp d
  cases I with
  | nil => exact ⟨2,by decide,by decide,by decide⟩
  | cons x xs =>
    have le := bounded prime (legalI.2 x List.mem_cons_self).2.le (dv x List.mem_cons_self)
    obtain ⟨q,mem,pq,transfer⟩ := transfers ⟨p,by omega⟩ prime
    refine ⟨q,List.mem_toFinset.mpr mem,pq,(common ..).mpr ?_⟩
    intro i hi
    exact transfer _ (by rw [←correct];exact inside _ (legalI.2 i hi)) (dv i hi)

set_option maxRecDepth 8000 in
theorem unique_tail {n : ℕ} {D : Finset ℕ} (h : 6 ≤ n) (ok : serves n D) :
    thirteen ⊆ D := by
  have f := restrict h ok
  have base := FiveColumns.forced_ten (D:=D) (restrict (by decide : 5 ≤ 6) f)
  have a : 29 ∈ D := force f [66,105,10,26,45,76] (by unfold valid;decide)
    (by decide) (by decide +kernel)
  have b : 67 ∈ D := force f [64,105,10,13,45,95] (by unfold valid;decide)
    (by decide) (by decide +kernel)
  have c : 199 ∈ D := force f [64,105,75,13,45,95] (by unfold valid;decide)
    (by decide) (by decide +kernel)
  have sub : thirteen ⊆ insert 29 (insert 67 (insert 199 FiveColumns.needed)) := by decide +kernel
  exact sub.trans (Finset.insert_subset a (Finset.insert_subset b (Finset.insert_subset c base)))

end PrimeWorkshop.Horizon

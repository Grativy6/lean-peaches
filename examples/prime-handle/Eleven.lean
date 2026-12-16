import TestPool
import Sixth

/-! Five integers above 4561 supply all the other labels needed in row
4566. The checks concern arbitrary panels, with repeated positions allowed. -/
namespace PrimeWorkshop.Handle
open Frontier

def pool : List ℕ := [2,3,5,7,11,13,83,163,761,2281,4561]
def base : List ℕ := [2,3,11,83,761]
def nine : List ℕ := [2,3,5,7,11,13,83,163,761]
def three : Finset ℕ := {3,7,761}
def ten : Finset ℕ := insert 4561 nine.toFinset
def six (p : ℕ) := insert p base.toFinset

theorem labels : ∀ q ∈ pool, Nat.Prime q := by norm_num [pool]

theorem all_needed : reduction 4566 pool.toFinset := by
  have red := pool_window long.1 long.2.1 (by decide)
  have valid : PrimeRoutes.valid pool.toFinset :=
    fun p h => labels p (List.mem_toFinset.mp h)
  have div (j : ℕ) (h : j ∈ Finset.Ioc 4561 4566) :
      j ∣ PrimeRoutes.code pool.toFinset ^ 3 := by
    obtain ⟨lowerJ,upperJ⟩ := Finset.mem_Ioc.mp h
    interval_cases j <;> decide +kernel
  intro p pr
  obtain ⟨q,mem,pq,g⟩ := red p pr
  refine ⟨q,?_,pq,g⟩
  rcases Finset.mem_insert.mp mem with rfl|rest
  · decide +kernel
  obtain ⟨j,hj,divide⟩ := (Finset.mem_filter.mp rest).2.2
  exact (PrimeRoutes.named valid pq).mp (pq.dvd_of_dvd_pow (divide.trans (div j hj)))

theorem whole (k : ℕ) : serves 4566 k pool.toFinset := by
  intro I hi ne
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨q,mem,pq,f⟩ := all_needed p pr
  exact ⟨q,mem,pq,(common ..).mpr fun i h => f i (hi.2 i h) ((common ..).mp d i h)⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem at_most {k : ℕ} {ps : List ℕ} (sub : ps ⊆ pool)
    (ok : check 4566 k pool ps = true) : serves 4566 k ps.toFinset :=
  sound (by decide) all_needed (fun _ h => labels _ (sub h)) ok

theorem firstTwo : serves 4566 1 ({3,761} : Finset ℕ) := by
  rw [show ({3,761} : Finset ℕ) = [3,761].toFinset by decide]
  exact at_most (by simp [pool,List.subset_def]) (by decide +kernel)

theorem atTwo : serves 4566 2 three := by
  rw [show three = [3,7,761].toFinset by decide]
  exact at_most (by simp [pool,List.subset_def]) (by decide +kernel)

theorem spareTwo : serves 4566 2 ([3,11,83,761].toFinset) :=
  at_most (by simp [pool,List.subset_def]) (by decide +kernel)

theorem left : serves 4566 3 (six 13) := by
  rw [show six 13 = (13::base).toFinset by decide]
  exact at_most (by simp [pool,base,List.subset_def]) (by decide +kernel)

theorem right : serves 4566 3 (six 4561) := by
  rw [show six 4561 = (4561::base).toFinset by decide]
  exact at_most (by simp [pool,base,List.subset_def]) (by decide +kernel)

theorem atFive : serves 4566 5 ten := by
  rw [show ten = (4561::nine).toFinset by decide]
  exact at_most (by simp [pool,nine,List.subset_def]) (by decide +kernel)

theorem atFour (p : ℕ) (h : p ∈ names) :
    serves 4566 4 (insert p nine.toFinset) := by
  have all : ∀ q ∈ names, check 4566 4 pool (q::nine) = true := by decide +kernel
  have prime : ∀ q ∈ (p::nine), Nat.Prime q := by
    have sub : nine ⊆ pool := by simp [nine,pool,List.subset_def]
    exact List.forall_mem_cons.mpr ⟨actual4566.2.2.2.1 p h,fun _ e => labels _ (sub e)⟩
  rw [←List.toFinset_cons]
  exact sound (by decide) all_needed prime (all p h)

#print axioms atFour
#print axioms atFive

end PrimeWorkshop.Handle

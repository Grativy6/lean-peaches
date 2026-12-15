import Cutoff
import NextPower

/-! Use the published prime-product rows at exponent zero.
On a restricted roster all of them can be needed just to *detect*
the failure of one new Boolean question. -/
namespace PrimeWorkshop.Small
open PrimeWorkshop.NextPower

def family (s : Finset ℕ) := s.image (row s 0)
def isOne (x : ℕ) := decide (x=1)

variable {s : Finset ℕ}

theorem different (h : Roster s) :
    Set.InjOn (row s 0) (↑s : Set ℕ) := by
  intro p hp q _ eq
  by_contra ne
  apply own (k:=0) h hp
  rw [eq]
  exact others hp ne

theorem not_one (h : Roster s) : 1 ∉ family s := by
  intro hi
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hi
  by_cases e : 2=j
  · have d : 3 ∣ row s 0 j := others h.three (by omega)
    rw [eq] at d
    exact (by decide : ¬ 3 ∣ 1) d
  · have d : 2 ∣ row s 0 j := others h.two e
    rw [eq] at d
    exact (by decide : ¬ 2 ∣ 1) d

/-- Having both anchors forces a common residue to be zero. A prime
dividing the product then encounters its own exceptional row. -/
theorem no_fixed (h : Roster s) (p : ℕ) (hp : p.Prime) (r : ℕ) :
    ¬ common (rem p) (family s).toList r := by
  intro same
  have each (j : ℕ) (hj : j ∈ s) : row s 0 j % p = r :=
    same _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hj))
  have div : p ∣ row s 0 3 :=
    anchors h (show row s 0 2 ≡ row s 0 3 [MOD p] from
      (each 2 h.two).trans (each 3 h.three).symm)
  have dp : p ∣ product s := by
    have k := div.trans (Nat.dvd_mul_left _ 3)
    rwa [restore h.three, pow_one] at k
  obtain ⟨j,hj,dj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp dp
  have inS : p ∈ s := ((h.primes j hj).dvd_iff_eq hp.ne_one).mp dj ▸ hj
  apply own (k:=0) h inS
  rw [pow_one]
  exact Nat.dvd_of_mod_eq_zero ((each p inS).trans
    ((each 3 h.three).symm.trans (Nat.mod_eq_zero_of_dvd div)))

theorem hidden (h : Roster s) :
    same Nat.Prime (family s).toList (1 :: (family s).toList) ∧
    ¬ agree isOne (family s).toList (1 :: (family s).toList) := by
  have mem : row s 0 2 ∈ (family s).toList :=
    Finset.mem_toList.mpr (Finset.mem_image_of_mem _ h.two)
  constructor
  · refine ⟨by simp [List.ne_nil_of_mem mem], ?_⟩
    intro p hp r
    have none := no_fixed h p hp r
    exact iff_of_false none (fun more ↦ none (fun x hx ↦ more x (List.mem_cons_of_mem _ hx)))
  · intro matchOne
    have absent : common isOne (family s).toList false := by
      intro x hx
      have ne : x≠1 := by rintro rfl; exact not_one h (Finset.mem_toList.mp hx)
      simp [isOne,ne]
    have no := (matchOne.2 false).mp absent _ List.mem_cons_self
    exact (by decide : isOne 1 ≠ false) no

/-- Every proper sublist in terms of distinct values exposes the extra 1. -/
theorem need_every (h : Roster s) {ys : List ℕ} (sub : ys ⊆ (family s).toList)
    (old : same Nat.Prime ys (1::ys)) : (family s).toList ⊆ ys := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hz)
  by_contra erased
  have zero : common (rem i) ys 0 := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp (sub hw))
    have ne : i≠j := fun eq ↦ erased (eq.symm ▸ hw)
    exact Nat.mod_eq_zero_of_dvd (show i ∣ row s 0 j by simpa using others (k:=0) hi ne)
  have falseAtOne := (old.2 i (h.primes i hi) 0).mp zero _ List.mem_cons_self
  exact (h.primes i hi).ne_one (Nat.eq_one_of_dvd_one (Nat.dvd_of_mod_eq_zero falseAtOne))

theorem no_bound (k : ℕ) :
    ∃ xs : List ℕ, k ≤ xs.toFinset.card ∧ 1 ∉ xs ∧
      same Nat.Prime xs (1::xs) ∧ ¬ agree isOne xs (1::xs) ∧
      ∀ ys ⊆ xs, same Nat.Prime ys (1::ys) → xs ⊆ ys := by
  obtain ⟨t,h,n,-⟩ := jump k 1 (by decide)
  refine ⟨(family t).toList,?_,by simpa using not_one h,
    (hidden h).1,(hidden h).2,fun _ sub k ↦ need_every h sub k⟩
  simpa [family, Finset.card_image_of_injOn (different h)] using n

#print axioms no_fixed
#print axioms hidden
#print axioms need_every
#print axioms no_bound
end PrimeWorkshop.Small

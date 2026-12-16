import CleanPeaches.Translation.Residue
import Mathlib.Tactic

/-! A roster is a finite set of names. Distinct names may supply equal values.
The period is zero for a single exact value. Empty lists are handled separately. -/
namespace PrimeWorkshop.Common
noncomputable section
open CleanPeaches.Residue Finset

variable {I : Type*} [DecidableEq I] (v : I → ℕ) (s : Finset I)

def record := summarize (s.toList.map v)
def period := ((record v s).map Class.period).getD 0
def after (i : I) := period v (s.erase i)

omit [DecidableEq I] in
theorem supplied : record v s ≠ none ↔ s.Nonempty := by
  simp [record,no_rows]

omit [DecidableEq I] in
theorem all_at (m a : ℕ) : agree (record v s) m a ↔ ∀ i∈s, v i % m = a := by
  simp [record, agrees_iff]

omit [DecidableEq I] in
theorem divides (m : ℕ) :
    m ∣ period v s ↔ ∀ i∈s, ∀ j∈s, v i ≡ v j [MOD m] := by
  constructor
  · intro d i hi j hj
    obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp ((supplied v s).mpr ⟨i,hi⟩)
    simp only [period,e,Option.map_some,Option.getD_some] at d
    have same := (all_at v s m (c.base % m)).mp (by rw [e]; exact ⟨d,rfl⟩)
    exact (same i hi).trans (same j hj).symm
  · intro h
    rcases s.eq_empty_or_nonempty with hs|⟨i,hi⟩
    · simp [hs,period,record,summarize]
    have a := (all_at v s m (v i % m)).mpr (fun j hj ↦ h j hj i hi)
    obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp ((supplied v s).mpr ⟨i,hi⟩)
    rw [e] at a
    simpa [period,e] using (show m ∣ c.period from a.1)

omit [DecidableEq I] in
theorem same {i j : I} (hi : i ∈ s) (hj : j ∈ s) : v i ≡ v j [MOD period v s] :=
  (divides v s _).mp (dvd_refl _) i hi j hj

omit [DecidableEq I] in
theorem from_member {i : I} (hi : i ∈ s) :
    record v s = some (make (period v s) (v i)) := by
  obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp ((supplied v s).mpr ⟨i,hi⟩)
  have all := (all_at v s c.period c.base).mp (by rw [e]; exact ⟨dvd_refl _,c.normalized⟩)
  simp only [period,e,Option.map_some,Option.getD_some]
  exact congrArg some (Class.ext rfl (all _ hi).symm)

theorem grows (i : I) : period v s ∣ after v s i :=
  (divides v (s.erase i) _).mpr fun _ h _ k ↦
    same v s (mem_of_mem_erase h) (mem_of_mem_erase k)

theorem overlap (size : 3 ≤ s.card) (i j : I) : ∃ k ∈ s, k≠i ∧ k≠j := by
  have bound : ({i,j} : Finset I).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨k,mem,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < s.card by omega)
  exact ⟨k,mem,by simpa using n⟩

/-- A common survivor makes the two agreement relations meet at the original modulus. -/
theorem meet (size : 3 ≤ s.card) {i j : I} (ne : i≠j) :
    Nat.gcd (after v s i) (after v s j) = period v s := by
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd (grows v s i) (grows v s j))
  obtain ⟨k,hk,ki,kj⟩ := overlap s size i j
  let d := Nat.gcd (after v s i) (after v s j)
  have via (x : I) (hx : x∈s) : v x ≡ v k [MOD d] := by
    by_cases hi : x=i
    · subst x
      exact (same v (s.erase j) (mem_erase.mpr ⟨ne,hx⟩) (mem_erase.mpr ⟨kj,hk⟩)).of_dvd
        (Nat.gcd_dvd_right _ _)
    · exact (same v (s.erase i) (mem_erase.mpr ⟨hi,hx⟩) (mem_erase.mpr ⟨ki,hk⟩)).of_dvd
        (Nat.gcd_dvd_left _ _)
  exact (divides v s d).mpr fun x hx y hy ↦ (via x hx).trans (via y hy).symm

#print axioms divides
#print axioms meet
#print axioms from_member
end
end PrimeWorkshop.Common

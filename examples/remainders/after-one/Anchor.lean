import Common
import Mathlib.Data.Nat.ModEq

/-! Recover all the post-withdrawal bases using two original readings at encoding time.
Neither source name is lost to a value-level deduplication. -/
noncomputable section
namespace PrimeWorkshop.Common
open Finset CleanPeaches.Residue
variable {I : Type*} [DecidableEq I] (v : I → ℕ) (s : Finset I)

def works (z : ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s.erase i, z ≡ v j [MOD after v s i]

def factor (i : I) := after v s i / period v s

theorem factors (size : 3 ≤ s.card) (nonzero : 0 < period v s) {i j : I} (ne : i ≠ j) :
    (factor v s i).Coprime (factor v s j) := by
  unfold factor
  have pos : 0 < Nat.gcd (after v s i) (after v s j) := by rwa [meet v s size ne]
  simpa only [meet v s size ne] using Nat.coprime_div_gcd_div_gcd pos

theorem original {k : I} (hk : k ∈ s) :
    works v s (v k) ↔ after v s k = period v s := by
  constructor
  · intro all
    refine Nat.dvd_antisymm ((divides v s _).mpr ?_) (grows v s k)
    have any (i : I) (hi : i ∈ s) : v k ≡ v i [MOD after v s k] := by
      by_cases e : i=k
      · rw [e]
      · exact all k hk i (mem_erase.mpr ⟨e,hi⟩)
    exact fun i hi j hj ↦ (any i hi).symm.trans (any j hj)
  · intro fixed i hi j hj
    by_cases e : k=i
    · subst i
      rw [fixed]
      exact same v s hk (mem_of_mem_erase hj)
    · exact same v (s.erase i) (mem_erase.mpr ⟨e,hk⟩) hj

theorem recovers (size : 3 ≤ s.card) {z : ℕ} (h : works v s z) {i : I} (hi : i ∈ s) :
    record v (s.erase i) = some (make (after v s i) z) := by
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < s.card by omega) i
  have present := mem_erase.mpr ⟨ne,hj⟩
  rw [from_member v (s.erase i) present]
  exact congrArg some (Class.ext rfl (h i hi j present).symm)

private theorem scale_gap {a b d m t r : ℕ} (lo : a ≤ b) (sameAB : a ≡ b [MOD d])
    (dv : d ∣ m) (cong : t ≡ r [MOD m/d]) :
    a+t*(b-a) ≡ a+r*(b-a) [MOD m] := by
  have drop : m ∣ m/d*(b-a) := by
    have h := mul_dvd_mul (dvd_refl (m/d)) ((Nat.modEq_iff_dvd' lo).mp sameAB)
    rwa [Nat.div_mul_cancel dv] at h
  exact ((cong.mul_right' (b-a)).of_dvd drop).add_left a

/-- Choose u and w by name with u's value no larger. A single simultaneous
congruence on t uses the factors at these two names. -/
theorem construct (size : 3 ≤ s.card) {u w : I} (hu : u∈s) (hw : w∈s)
    (ne : u≠w) (lo : v u ≤ v w) :
    ∃ t : ℕ, works v s (v u + t*(v w-v u)) := by
  by_cases zero : period v s = 0
  · refine ⟨0,?_⟩
    rw [zero_mul,add_zero,original v s hu]
    exact Nat.dvd_antisymm (zero ▸ dvd_zero _) (grows v s u)
  obtain ⟨t,one,nil⟩ := Nat.chineseRemainder
    (factors v s size (Nat.pos_of_ne_zero zero) ne) 1 0
  have eq := same v s hu hw
  have atU := scale_gap lo eq (grows v s u) one
  have atW := scale_gap lo eq (grows v s w) nil
  rw [one_mul,Nat.add_sub_of_le lo] at atU
  rw [zero_mul,add_zero] at atW
  refine ⟨t,?_⟩
  intro i hi j hj
  by_cases eu : u=i
  · subst i
    exact atU.trans (same v (s.erase u) (mem_erase.mpr ⟨ne.symm,hw⟩) hj)
  have here := mem_erase.mpr ⟨eu,hu⟩
  apply Nat.ModEq.trans _ (same v (s.erase i) here hj)
  by_cases ew : w=i
  · subst i
    exact atW
  have h := same v (s.erase i) here (mem_erase.mpr ⟨ew,hw⟩)
  have gap := (Nat.modEq_iff_dvd' lo).mp h
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right gap t)).add_left (v u)
    |>.trans (by rw [add_zero])

theorem exists_base (size : 3 ≤ s.card) : ∃ z, works v s z := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < s.card by omega) i
  rcases le_total (v i) (v j) with lo|lo
  · obtain ⟨_,h⟩ := construct v s size hi hj ne.symm lo
    exact ⟨_,h⟩
  · obtain ⟨_,h⟩ := construct v s size hj hi ne lo
    exact ⟨_,h⟩

#print axioms factors
#print axioms original
#print axioms recovers
#print axioms construct
#print axioms exists_base
end PrimeWorkshop.Common

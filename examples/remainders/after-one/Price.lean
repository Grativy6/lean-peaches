import Anchor
import Mathlib.Algebra.GCDMonoid.Finset

/-! Extra label cost conditional on the baseline and the named periods.
All natural-valued assignments are allowed, with no cap on a source value. -/
noncomputable section
namespace PrimeWorkshop.Common
open Finset CleanPeaches.Residue

variable {I : Type*} [DecidableEq I] (v : I → ℕ) (s : Finset I)

def joint := s.lcm (after v s)

def outputs (w : I → ℕ) := ∀ i∈s, record v (s.erase i) = record w (s.erase i)
def known (w : I → ℕ) := record v s = record w s ∧ ∀ i∈s, after v s i = after w s i

theorem joint_iff (a b : ℕ) : a ≡ b [MOD joint v s] ↔
    ∀ i∈s, a ≡ b [MOD after v s i] := by
  simp only [Nat.ModEq,← gap_iff,joint,Finset.lcm_dvd_iff]

theorem baseline (size : 3 ≤ s.card) {z : ℕ} (h : works v s z) :
    record v s = some (make (period v s) z) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < s.card by omega) i
  have e := (h i hi j (mem_erase.mpr ⟨ne,hj⟩)).of_dvd (grows v s i)
  rw [from_member v s hj]
  exact congrArg some (Class.ext rfl e.symm)

theorem joint_dvd (size : 3 ≤ s.card) : period v s ∣ joint v s := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  exact (grows v s i).trans (Finset.dvd_lcm hi)

theorem outputs_iff (size : 3 ≤ s.card) {w : I → ℕ}
    (equal : ∀ i∈s, after v s i = after w s i)
    {a b : ℕ} (ha : works v s a) (hb : works w s b) :
    outputs v s w ↔ a ≡ b [MOD joint v s] := by
  rw [joint_iff]
  constructor
  · intro h i hi
    have eq := h i hi
    rw [recovers v s size ha hi,recovers w s size hb hi,← equal i hi] at eq
    exact congrArg Class.base (Option.some.inj eq)
  · intro h i hi
    rw [recovers v s size ha hi,recovers w s size hb hi,← equal i hi]
    exact congrArg some (Class.ext rfl (h i hi))

/-- A label k below the ratio reconstructs every withdrawal record from
the already known periods and baseline. -/
theorem upper (size : 3 ≤ s.card) (hp : 0 < joint v s) :
    ∃ b k : ℕ, record v s = some (make (period v s) b) ∧ b < period v s ∧
      k < joint v s / period v s ∧
      ∀ i∈s, record v (s.erase i) = some (make (after v s i) (b + period v s * k)) := by
  obtain ⟨z,hz⟩ := exists_base v s size
  have dvd := joint_dvd v s size
  have pos := Nat.pos_of_dvd_of_pos dvd hp
  let r := z % joint v s
  have nz : r < joint v s := Nat.mod_lt _ hp
  have h : works v s r := by
    intro i hi j hj
    exact Nat.ModEq.trans (show r ≡ z [MOD after v s i] from
      Nat.mod_mod_of_dvd z (Finset.dvd_lcm hi)) (hz i hi j hj)
  refine ⟨r % period v s,r / period v s,?_,Nat.mod_lt _ pos,?_,?_⟩
  · rw [baseline v s size h]
    exact congrArg some (Class.ext rfl (Nat.mod_mod r _).symm)
  · rw [Nat.div_lt_iff_lt_mul pos,Nat.div_mul_cancel dvd]
    exact nz
  · intro i hi
    rw [Nat.mod_add_div]
    exact recovers v s size h hi

#print axioms outputs_iff
#print axioms upper
end PrimeWorkshop.Common

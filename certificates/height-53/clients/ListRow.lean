import clients.MovingScale
import clients.PrefixRepair

/-! Verify a proposed signed row as two lists of (positive modulus, unsigned
coefficient). Repeated moduli are legal. The lists are inputs to a theorem,
not an external oracle. -/
namespace CleanPeaches.ListRow
open Finset HeightTen ResidueRow SignedAbel

abbrev Terms := List (ℕ × ℕ)

def valid : Terms → Bool
  | [] => true
  | (d,_)::xs => decide (0 < d) && valid xs

def mass : Terms → ℕ
  | [] => 0
  | (d,b)::xs => b*(d-1) + mass xs

def cap : Terms → ℕ
  | [] => 0
  | (d,b)::xs => b*(d^2/4) + cap xs

def amount : Terms → ℕ → ℕ
  | [], _ => 0
  | (d,b)::xs, k => b*tooth d k + amount xs k

theorem bounded (l : Terms) (k : ℕ) : amount l k ≤ cap l := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨d,b⟩ := x
    rw [amount,cap]
    have h : tooth d k ≤ d^2/4 :=
      (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by rw [Nat.mul_comm]; exact tooth_le d k)
    exact Nat.add_le_add (Nat.mul_le_mul_left b h) ih

theorem initial {l : Terms} (ok : valid l = true) : amount l 0 = mass l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,b⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [amount,mass,ih ok.2]
    by_cases h : d=1
    · simp [h,tooth]
    · have p : 1 < d := by omega
      simp [tooth,Nat.mod_eq_of_lt p]

def emptyRow : ResidueRow where
  support := ∅
  positive _ p := (notMem_empty _ p).elim
  weight _ := 0

def atom (d b : ℕ) (pos : 0 < d) : ResidueRow where
  support := {d}
  positive i hi := by simpa [mem_singleton.mp hi] using pos
  weight _ := 2*(b:ℚ)*d

theorem empty_read (k : ℕ) : emptyRow.value k = 0 := by simp [emptyRow,value,rowSum]

theorem atom_read (b k : ℕ) {d : ℕ} (p : 0 < d) :
    (atom d b p).value k = 2*(b:ℚ)*((k%d:ℕ):ℚ) := by
  change (∑ j : ↥({d}:Finset ℕ), 2*(b:ℚ)*d * (((k%j.val:ℕ):ℚ)/j.val)) = _
  rw [sum_coe_sort _ (fun j ↦ 2*(b:ℚ)*d * (((k%j:ℕ):ℚ)/j)),sum_singleton]
  field_simp

theorem represents {l : Terms} (ok : valid l = true) :
    ∃ r : ResidueRow, ∀ k : ℕ,
      (amount l (k+1):ℚ) - amount l k = (mass l:ℚ) - r.value (k+1) := by
  induction l with
  | nil => exact ⟨emptyRow, fun k ↦ by simp [amount,mass,empty_read]⟩
  | cons x xs ih =>
    obtain ⟨d,b⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨r,hr⟩ := ih ok.2
    refine ⟨r.addScaled (atom d b ok.1) 1,fun k ↦ ?_⟩
    rw [value_addScaled,atom_read,amount,amount,mass]
    push_cast [Nat.cast_sub ok.1]
    linear_combination hr k + (b:ℚ) * difference ok.1 k

structure Data where
  positive : Terms
  negative : Terms
  den : ℕ
  ceiling : ℕ
  deriving Repr

namespace Data

def ready (x : Data) : Prop :=
  valid x.positive = true ∧ valid x.negative = true ∧
  0 < x.den ∧ mass x.positive = x.den + mass x.negative ∧
  cap x.positive ≤ x.den + x.ceiling ∧ x.den + cap x.negative ≤ x.ceiling

instance (x : Data) : Decidable x.ready := by unfold ready; infer_instance

def negativePart (x : Data) (k : ℕ) := x.den + amount x.negative k
def running (x : Data) := AbelCounter.primitive (amount x.positive) x.negativePart x.den

theorem row {x : Data} (ok : x.ready) : ∃ r : ResidueRow, Prefix r x.running := by
  obtain ⟨p,q,d,bal,_,_⟩ := ok
  obtain ⟨pos,hp⟩ := represents p
  obtain ⟨neg,hq⟩ := represents q
  let r := emptyRow.addScaled (pos.addScaled neg (-1)) (1/(x.den:ℚ))
  refine ⟨r,?_,fun k ↦ ?_⟩
  · rw [running,AbelCounter.primitive,initial p,negativePart,initial q,bal,sub_self,zero_div]
  unfold r
  rw [running,AbelCounter.primitive,AbelCounter.primitive,
    negativePart,negativePart,value_addScaled,value_addScaled,empty_read]
  have a := hp k
  rw [bal,Nat.cast_add] at a
  rw [Nat.cast_add,Nat.cast_add]
  field_simp
  linarith only [a,hq k]

theorem bound {x : Data} (ok : x.ready) (k : ℕ) :
    |(x.running k:ℝ)| ≤ (x.ceiling:ℝ)/x.den := by
  obtain ⟨_,_,d,_,hi,lo⟩ := ok
  rw [running,AbelCounter.primitive_abs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold FiniteRadius.gap negativePart
  have p := bounded x.positive k
  have n := bounded x.negative k
  omega

end Data
end CleanPeaches.ListRow

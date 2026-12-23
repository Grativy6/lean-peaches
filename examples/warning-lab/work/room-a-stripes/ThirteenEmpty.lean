import TailRoots
import LogDeficit

noncomputable section
namespace Stripes.Density
open Polynomial Window.Settling Finset
open scoped Classical

/-- A useful failed shortcut. At length twelve we already need
    more than twelve addresses with no root in their disk. -/
def bills : List (ℕ × ℕ) :=
  [(0,0),(1,1),(2,3),(3,4),(4,7),(5,8),(6,10),(7,11),(8,15),(9,16),(10,18),(11,19),(15,26)]

def tested (row : ℕ × ℕ) : Bool :=
  let a := row.1
  let h := row.2
  small 4095 a 12 a h 1 0 0 0 && decide (a≤4095 ∧ h+12 ≤ totalCost a 12 a+a)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem all_bills : bills.all tested := by decide +kernel

theorem segment_size (k a d : ℕ) :
    degree2 (onDisk a d (segment k k))=size k a d := by
  have ev (i : ℕ) (le : i ≤ k) :
      (cleared k).eval (i:ℤ) = (k.factorial:ℤ) * 2^i := by
    rw [cleared_at,Window.K.saturated _ _ le]
    push_cast
    rfl
  rw [interpolate k (cleared k) (cleared_degree k).2.le ev,disk_mul]
  have sign : onDisk a d (C ((-1:ℤ)^k)) = C ((-1:ℤ)^k) := by simp [onDisk]
  rw [sign,product_degree _ _ (by simp) (disk_nonzero (cleared_degree _).1.ne_zero _ _)]
  have le := ordinary_bound (C ((-1:ℤ)^k))
  rw [natDegree_C] at le
  rw [Nat.eq_zero_of_le_zero le,zero_add]
  rfl

def selected := (bills.map Prod.fst).toFinset

theorem empty_selected {a : ℕ} (mem : a ∈ selected) :
    a ≤ 4095 ∧ size 4095 a 12=0 ∧ roots 4095 a 12=0 := by
  obtain ⟨⟨i,h⟩,inTable,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  change i=a at eq
  subst i
  have check := List.all_eq_true.mp all_bills _ inTable
  simp only [tested,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨digits,le,price⟩ := check
  have layer := unit_layer (unit_digit digits)
  have whole := Tree.final_degree (x:=a) (by omega) (by decide)
    (ready_of_layer layer price) le
  rw [segment_size,layer.degree,ite_eq_right (by omega),add_zero] at whole
  refine ⟨le,whole,?_⟩
  exact Nat.eq_zero_of_le_zero ((count_bound _).trans whole.le)

theorem thirteen : 12 < (weakSet 4095 12).card := by
  have incl : selected ⊆ weakSet 4095 12 := by
    intro i hi
    obtain ⟨le,zero,_⟩ := empty_selected hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),le,by simp [surplus,zero]⟩
  have num : selected.card=13 := by decide +kernel
  exact lt_of_lt_of_le (by omega : 12 < selected.card) (card_le_card incl)

end Stripes.Density

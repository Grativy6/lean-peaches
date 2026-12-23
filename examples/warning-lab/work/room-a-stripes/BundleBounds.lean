import BundleCheck
import TreeCount

noncomputable section
namespace Stripes.Bundle
open Polynomial

variable {a c d u k i v : ℕ} {P Q : ℤ[X]}

def Bounded (P : ℤ[X]) (r : ℕ) := ∀ j, (P.coeff j).natAbs ≤ r

theorem scale_bound (h : Bounded P u) (z : ℤ) : Bounded (C z*P) (z.natAbs*u) := by
  intro j
  rw [coeff_C_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (h j)

theorem sum_bound (h : Bounded P u) (g : Bounded Q v) :
    Bounded (P+Q) (u+v) := by
  intro j
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h j) (g j))

def width (a c d : ℕ) := a+c+2^d+1

theorem pole_bound (h : Bounded P u) (le : i ≤ c) (a d : ℕ) :
    Bounded (onDisk a d (pole i)*P) (width a c d*u) := by
  have shift : Bounded (X*P) u := by
    intro j
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul];exact h j
  rw [pole_term,add_mul,mul_assoc]
  have small : ((a:ℤ)-i).natAbs ≤ a+c := by omega
  have pow : ((2:ℤ)^d).natAbs = 2^d := by rw [Int.natAbs_pow];rfl
  intro j
  apply (sum_bound (scale_bound h _) (scale_bound shift _) j).trans
  rw [← Nat.add_mul,pow]
  exact Nat.mul_le_mul_right _ (by unfold width;omega)

theorem base_bound (le : i ≤ c) (a d : ℕ) :
    Bounded (onDisk a d (base i)) ((width a c d)^(i+1)) := by
  induction i with
  | zero =>
    have one : Bounded 1 1 := by intro j;simp [coeff_one];split <;> simp
    have z := pole_bound one le a d
    simpa [pole,base] using z
  | succ i ih =>
    rw [base_next,disk_mul,pow_succ' _ (i+1)]
    exact pole_bound (ih (by omega)) le _ _

theorem coefficient_cost (k i : ℕ) : (w k i).natAbs ≤ (2*(k+1))^i := by
  rw [w,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow k i).trans
    (Nat.pow_le_pow_left (by omega : k≤k+1) _))

theorem segment_bound (le : i ≤ c) (k a d : ℕ) :
    Bounded (onDisk a d (segment k i)) ((i+1)*(2*(k+1)*width a c d)^i) := by
  induction i with
  | zero =>
    simp only [segment,onDisk,one_comp,pow_zero,mul_one]
    intro j
    simp [coeff_one]
    split <;> simp
  | succ i ih =>
    have prior := ih (by omega)
    rw [segment_next,disk_add,disk_mul,disk_mul,
      show onDisk a d (C (w k (i+1)))=C (w k (i+1)) by simp [onDisk]]
    intro j
    apply (sum_bound (pole_bound prior le a d)
      (scale_bound (base_bound (by omega : i≤c) a d) _) j).trans
    have grow : width a c d ≤ 2*(k+1)*width a c d :=
      Nat.le_mul_of_pos_left _ (by omega)
    calc
      _ ≤ (2*(k+1)*width a c d)*((i+1)*(2*(k+1)*width a c d)^i) +
          (2*(k+1))^(i+1)*width a c d^(i+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ grow) (Nat.mul_le_mul_right _ (coefficient_cost _ _))
      _ = _ := by rw [← mul_pow];ring

end Stripes.Bundle

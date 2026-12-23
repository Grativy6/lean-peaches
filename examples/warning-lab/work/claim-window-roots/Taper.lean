import Single
noncomputable section
namespace Window.Roots
open Polynomial Window.Settling Window.FiniteHits

-- Weight coefficients by their distance from the leading term.
def radius (k : ℕ) := 2*k^2

theorem geometric (j b : ℕ) :
    radius j ^ (b+1) + (2*j+1)*radius j ^ b ≤ radius (j+1) ^ (b+1) := by
  have le : radius j+(2*j+1)≤radius (j+1) := by unfold radius;nlinarith
  rw [pow_succ',←add_mul,pow_succ']
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left (by omega) _)

theorem shift_bound {P : ℤ[X]} {r j : ℕ}
    (h : ∀ i≤j, (P.coeff i).natAbs ≤ r^(j-i))
    (i : ℕ) (le : i≤j) :
    ((X*P).coeff i).natAbs ≤ r^(j-i+1) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,show j-(i+1)+1=j-i by omega]
    exact h i (by omega)

theorem taper (k : ℕ) :
    (∀ i≤k, ((falling k).coeff i).natAbs ≤ radius k^(k-i)) ∧
    (∀ i≤k, ((cleared k).coeff i).natAbs ≤ radius k^(k-i)) := by
  induction k with
  | zero =>
    constructor <;> intro i le <;> have eq : i=0 := by omega
    · simp [eq,falling]
    · simp [eq,cleared]
  | succ j ih =>
    have below (i : ℕ) (le : i≤j) :
        ((falling (j+1)).coeff i).natAbs ≤
          radius j^(j-i+1)+j*radius j^(j-i) := by
      rw [falling,sub_mul,coeff_sub]
      apply (Int.natAbs_sub_le _ _).trans
      rw [coeff_C_mul,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add (shift_bound ih.1 i le) (Nat.mul_le_mul_left _ (ih.1 i le))
    constructor
    · intro i le
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · have e := (show (falling (j+1)).leadingCoeff=1 from (falling_degree _).1.leadingCoeff)
        rw [leadingCoeff,(falling_degree _).2] at e
        simp [e]
      · have small : i≤j := by omega
        rw [show j+1-i=j-i+1 by omega]
        exact (below _ small).trans ((Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega : j≤2*j+1)) _).trans (geometric j _))
    · intro i le
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · have e := (show (cleared (j+1)).leadingCoeff=1 from (cleared_degree _).1.leadingCoeff)
        rw [leadingCoeff,(cleared_degree _).2] at e
        simp [e]
      · have small : i≤j := by omega
        rw [cleared,coeff_add,show j+1-i=j-i+1 by omega]
        apply (Int.natAbs_add_le _ _).trans
        rw [coeff_C_mul,Int.natAbs_mul,show ((j:ℤ)+1).natAbs=j+1 by omega]
        apply (Nat.add_le_add (Nat.mul_le_mul_left _ (ih.2 i small)) (below _ small)).trans
        convert geometric j (j-i) using 1
        ring

def perStep (k : ℕ) := 2*k.log2+3

theorem radius_bound (k : ℕ) : radius k≤2^perStep k := by
  calc
    _ ≤ 2*(2^(k.log2+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
    _ = _ := by rw [←pow_mul,←pow_succ'];congr 1;unfold perStep;omega

theorem small_entry (k i : ℕ) (le : i≤k) :
    ((cleared k).coeff i).natAbs ≤ (2^perStep k)^(k-i) :=
  ((taper k).2 i le).trans (Nat.pow_le_pow_left (radius_bound k) _)

end Window.Roots

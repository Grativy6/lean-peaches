import FourCoefficients
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
namespace Stripes
open Polynomial

def w (k j : ℕ) : ℤ := (-2)^j * (k.choose j : ℤ)

def base : ℕ → ℤ[X]
  | 0 => X
  | n+1 => (X - C (n+1 : ℤ))*base n

/-- The interpolation polynomial on indices 0 through n, keeping k fixed. -/
def segment (k : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | n+1 => (X - C (n+1 : ℤ))*segment k n + C (w k (n+1))*base n

def onDisk (a d : ℕ) (P : ℤ[X]) : ℤ[X] :=
  P.comp (C (a:ℤ) + C ((2:ℤ)^d)*X)

def first (P : ℤ[X]) : Four := ⟨P.coeff 0,P.coeff 1,P.coeff 2,P.coeff 3⟩

theorem first_add (P Q : ℤ[X]) : first (P+Q) = plus (first P) (first Q) := by
  simp [first,plus]

theorem first_mul (x y : ℤ) (P : ℤ[X]) :
    first ((C x+C y*X)*P) = prod x y (first P) := by
  have p1 : (X*P).coeff 1 = P.coeff 0 := coeff_X_mul P 0
  have p2 : (X*P).coeff 2 = P.coeff 1 := coeff_X_mul P 1
  have p3 : (X*P).coeff 3 = P.coeff 2 := coeff_X_mul P 2
  simp only [add_mul, mul_assoc, first, prod, coeff_add, coeff_C_mul,
    coeff_X_mul_zero, mul_zero, add_zero, p1,p2,p3]

theorem translate_step (n a d : ℕ) :
    onDisk a d (X-C (n+1 : ℤ)) =
      C ((a:ℤ)-(n+1))+C ((2:ℤ)^d)*X := by
  rw [onDisk,sub_comp,X_comp,C_comp,map_sub,add_sub_right_comm]

theorem stage_eq (k a d n : ℕ) :
    stage k a d n =
      (first (onDisk a d (segment k n)),first (onDisk a d (base n)),k.choose n) := by
  induction n with
  | zero =>
    have one : first 1 = ⟨1,0,0,0⟩ := by
      simp only [first,coeff_one]
      decide
    have x := first_mul (a:ℤ) ((2:ℤ)^d) 1
    rw [mul_one,one] at x
    simp only [stage,base,segment,onDisk,one_comp,X_comp,one,x,prod,Nat.choose_zero_right]
    simp
  | succ n ih =>
    have div : (k.choose n)*(k-n)/(n+1) = k.choose (n+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    have term (f : ℤ[X]) :
        first (onDisk a d ((X-C (n+1:ℤ))*f)) =
          prod ((a:ℤ)-(n+1)) ((2:ℤ)^d) (first (onDisk a d f)) := by
      rw [← first_mul,← translate_step]
      simp only [onDisk, mul_comp]
    have add (P Q : ℤ[X]) : onDisk a d (P+Q)=onDisk a d P+onDisk a d Q := by
      simp only [onDisk,add_comp]
    have scaled (b : ℤ) (f : ℤ[X]) :
        first (onDisk a d (C b*f)) = prod b 0 (first (onDisk a d f)) := by
      rw [← first_mul]
      simp [onDisk,mul_comp]
    rw [stage,ih,base,segment,add,first_add,term,term,scaled]
    simp only [div,w]

theorem link (k a d n : ℕ) : low k a d n = first (onDisk a d (segment k n)) := by
  rw [low,stage_eq]

/-- Coefficients not computed by the implementation do not affect the certificate. -/
theorem tail {v d i : ℕ} (a : ℕ) (f : ℤ[X]) (small : v+1 ≤ 4*d) (hi : 4 ≤ i) :
    (2:ℤ)^(v+1) ∣ (onDisk a d f).coeff i := by
  have shift : onDisk a d f = (taylor (a:ℤ) f).comp (C ((2:ℤ)^d)*X) := by
    rw [onDisk,taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_comm (C (a:ℤ))]
  rw [shift,comp_C_mul_X_coeff,← pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (small.trans (by
    rw [mul_comm d];exact Nat.mul_le_mul_right _ hi))) _

end Stripes

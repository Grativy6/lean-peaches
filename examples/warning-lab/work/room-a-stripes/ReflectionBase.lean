import MirrorKernel

noncomputable section
namespace Stripes.Reflection
open Polynomial

variable {a k l e t : ℕ}

/-- A word of allowance l agrees with the reflected input a-1-k. -/
def Paired (a e k l : ℕ) : Prop := k+l ≡ a-1 [MOD 2^e]

theorem Paired.flip (pair : Paired a e k l) : Paired a e l k := by
  simpa [Paired,add_comm] using pair

theorem Paired.reduce (pair : Paired a e k l) (le : t ≤ e) : Paired a t k l :=
  Nat.ModEq.of_dvd (pow_dvd_pow _ le) pair

theorem Paired.partner (left : Paired a e k l) {m : ℕ} (right : Paired a e k m) :
    l%2^e=m%2^e := Nat.ModEq.add_left_cancel' k
    ((show k+l ≡ a-1 [MOD 2^e] from left).trans (Nat.ModEq.symm right))

theorem Paired.high (pair : Paired (a+1) e k l) : (2:ℤ)^e ∣ (l:ℤ)-(a-k) := by
  have dv := Nat.modEq_iff_dvd.mp (show a ≡ k+l [MOD 2^e] from Nat.ModEq.symm pair)
  push_cast at dv
  rwa [show (l:ℤ)-(a-k)=(k:ℤ)+l-a by ring]

theorem Paired.polynomial (pair : Paired (a+1) e k l) (P : ℤ[X]) :
    (2:ℤ)^e ∣ P.eval (l:ℤ)-P.eval ((a:ℤ)-k) :=
  dvd_trans pair.high (sub_dvd_eval_sub _ _ P)

theorem representatives (a k e : ℕ) : ∃ l ≥ a, Paired a e k l := by
  let l := 2^e*(k+a+1)+(a-1)-k
  have le := Nat.le_mul_of_pos_left (k+a+1) (Nat.two_pow_pos e)
  refine ⟨l,by unfold l;omega,?_⟩
  have eq : k+l=2^e*(k+a+1)+(a-1) := by unfold l;omega
  rw [Paired,eq]
  simp [Nat.ModEq]

theorem shift (a : ℕ) (y : ℤ) : (base (a+1)).eval y = y*(base a).eval (y-1) := by
  induction a with
  | zero =>
    simp [base]
    ring
  | succ a ih =>
    rw [base,eval_mul,eval_sub,eval_X,eval_C,ih,base,eval_mul,eval_sub,eval_X,eval_C]
    push_cast
    ring

theorem reverse (a : ℕ) (y : ℤ) :
    (base a).eval ((a:ℤ)-y)=(-1:ℤ)^(a+1)*(base a).eval y := by
  induction a generalizing y with
  | zero => simp [base]
  | succ a ih =>
    rw [shift a y,base,eval_mul,eval_sub,eval_X,eval_C,Nat.cast_succ,
      show (a:ℤ)+1-y=(a:ℤ)-(y-1) by ring,ih,pow_succ _ (a+1)]
    ring

theorem Paired.product (pair : Paired (a+1) e k l) (even : 2 ∣ a+1) :
    (2:ℤ)^e ∣ (base a).eval (l:ℤ)-(base a).eval (k:ℤ) := by
  have dv := pair.polynomial (base a)
  rwa [reverse,Even.neg_one_pow (even_iff_two_dvd.mpr even),one_mul] at dv

theorem two_value (k : ℕ) : w k 2=2*(k:ℤ)*(k-1) := by
  have eq := Mirror.base_eval k 1
  norm_num [base] at eq
  rw [w]
  linear_combination -2*eq

theorem Paired.second (pair : Paired (a+1) e k l)
    (visible : (2:ℤ)^t ∣ (a:ℤ)-1) (le : t ≤ e) :
    (2:ℤ)^(t+1) ∣ w l 2-w k 2 := by
  have dv : (2:ℤ)^t ∣ (l:ℤ)+k-1 := by
    have := dvd_add (pair.reduce le).high visible
    rwa [show (l:ℤ)+k-1=l-(a-k)+(a-1:ℤ) by ring]
  rw [two_value,two_value,show 2*(l:ℤ)*(l-1)-2*(k:ℤ)*(k-1)=
    2*((l:ℤ)-k)*(l+k-1) by ring,pow_succ']
  exact mul_dvd_mul (dvd_mul_right _ _) dv

end Stripes.Reflection

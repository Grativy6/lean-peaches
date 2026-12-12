import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Semifield

/-! A single alternating sum of triangular weights has interior zeros.
Combine two different widths to obtain a positive lower bound on the
whole inner band. This is the real-variable part of the one-sided test. -/

noncomputable section
namespace CleanPeaches.Tent
open Finset

def sign (j : ℕ) : ℝ := if j%2 = 0 then -1 else 1
def ramp (T x : ℝ) := max (T-x) 0

def alt (N : ℕ) (T x : ℝ) :=
  ∑ j ∈ Ioc 0 N, sign j * ((j:ℝ) * ramp T (j*x))

def paired (N : ℕ) (x : ℝ) := alt N N x + 4 * alt N ((N:ℝ)/2) x

theorem sum_sign (n : ℕ) :
    (∑ j ∈ Ioc 0 n, sign j) = ((n%2:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih,sign]
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · simp [h,show (n+1)%2 = 1 by omega]
    · simp [h,show (n+1)%2 = 0 by omega]

def finite (n : ℕ) (T x : ℝ) :=
  ∑ j ∈ Ioc 0 n, sign j * ((j:ℝ) * (T-j*x))

theorem finite_value (n : ℕ) (T x : ℝ) :
    finite n T x = if n%2 = 0 then (n:ℝ)/2 * (((n:ℝ)+1)*x-T)
      else ((n:ℝ)+1)/2 * (T-(n:ℝ)*x) := by
  induction n with
  | zero => simp [finite]
  | succ n ih =>
    unfold finite at *
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih,sign,Nat.cast_add_one]
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · simp only [h,show (n+1)%2 = 1 by omega,ite_true,one_ne_zero,ite_false]
      ring
    · simp only [h,show (n+1)%2 = 0 by omega,ite_true,one_ne_zero,ite_false]
      ring

theorem reduce {N k : ℕ} {T x : ℝ} (hx : 1 ≤ x) (le : T ≤ N)
    (lo : (k:ℝ)*x ≤ T) (hi : T < ((k:ℝ)+1)*x) :
    alt N T x = finite k T x := by
  have kn : k ≤ N := Nat.cast_le (α:=ℝ) |>.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg k) hx).trans (lo.trans le))
  have sub : Ioc 0 k ⊆ Ioc 0 N := fun j hj ↦
    mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans kn⟩
  have xp := zero_le_one.trans hx
  unfold alt
  rw [← sum_subset (f:=fun j ↦ sign j * ((j:ℝ)*ramp T (j*x))) sub (by
    intro j hj out
    have kj : k+1 ≤ j := Nat.lt_of_not_ge (fun bad ↦ out (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,bad⟩))
    have cast : (k:ℝ)+1 ≤ j := by exact_mod_cast kj
    have big := hi.trans_le (mul_le_mul_of_nonneg_right cast xp)
    simp [ramp,max_eq_right (sub_nonpos.mpr big.le)])]
  apply sum_congr rfl
  intro j hj
  have small := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (mem_Ioc.mp hj).2) xp).trans lo
  rw [ramp,max_eq_left (sub_nonneg.mpr small)]

theorem bounds {N : ℕ} {T x : ℝ} (hx : 1 ≤ x) (nonneg : 0 ≤ T) (le : T ≤ N) :
    0 ≤ alt N T x ∧ alt N T x ≤ T/2 := by
  let k := ⌊T/x⌋₊
  have p := zero_lt_one.trans_le hx
  have lo : (k:ℝ)*x ≤ T := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have hi : T < ((k:ℝ)+1)*x := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  rw [reduce hx le lo hi,finite_value]
  split
  · have e := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α:=ℝ) k)
    have f := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) k)
    constructor <;> linarith only [lo,e,f]
  · have e := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α:=ℝ) k)
    have f := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) k)
    constructor <;> linarith only [lo,e,f]

theorem paired_bounds {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    0 ≤ paired N x ∧ paired N x ≤ 3*(N:ℝ)/2 := by
  have a := bounds (N:=N) hx (Nat.cast_nonneg N) le_rfl
  have b := bounds (N:=N) hx (by positivity : 0 ≤ (N:ℝ)/2)
    (half_le_self (Nat.cast_nonneg N))
  unfold paired
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

/-- Where the first weight is near a zero, the second contributes.
Both floor transitions, including exact divisibility, are allowed. -/
theorem paid {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (top : x ≤ (N:ℝ)/2) :
    (N:ℝ)/4 ≤ paired N x := by
  let u := (N:ℝ)/2
  let k := ⌊u/x⌋₊
  have xp := zero_lt_one.trans_le hx
  have up : 0 ≤ u := xp.le.trans top
  have lo : (k:ℝ)*x ≤ u := (le_div_iff₀ xp).mp (Nat.floor_le (by positivity))
  have hi : u < ((k:ℝ)+1)*x := (div_lt_iff₀ xp).mp (Nat.lt_floor_add_one _)
  have big : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ xp,one_mul];exact top)
  have bx : x ≤ (k:ℝ)*x := le_mul_of_one_le_left xp.le (by exact_mod_cast big)
  have full : (N:ℝ) = 2*u := by unfold u; ring
  have le : u ≤ N := half_le_self (Nat.cast_nonneg N)
  have half := (reduce hx le lo hi).trans (finite_value k u x)
  change (N:ℝ)/4 ≤ alt N N x + 4 * alt N u x
  rw [half]
  have enough : (N:ℝ)/4 ≤ (k:ℝ)*x := by linarith only [bx,hi,full]
  apply enough.trans
  rcases lt_or_ge (N:ℝ) (((2:ℝ)*k+1)*x) with first|second
  · have sel := reduce (N:=N) (k:=2*k) hx le_rfl
      (by push_cast; linarith only [lo,full]) (by push_cast; exact first)
    rw [sel,finite_value,ite_eq_left (by omega : 2*k%2=0)]
    push_cast
    have gap := mul_le_mul_of_nonneg_left first.le (Nat.cast_nonneg (α:=ℝ) k)
    split <;> rw [full] at gap ⊢ <;> linarith only [gap,lo,hi.le]
  · have sel := reduce (N:=N) (k:=2*k+1) hx le_rfl
      (by push_cast; exact second) (by push_cast;linarith only [hi,full])
    rw [sel,finite_value,ite_eq_right (by omega : (2*k+1)%2≠0)]
    push_cast
    have gap := mul_le_mul_of_nonneg_left second (Nat.cast_nonneg (α:=ℝ) k)
    split <;> rw [full] at gap second ⊢ <;> linarith only [gap,second,lo,hi.le]

end CleanPeaches.Tent

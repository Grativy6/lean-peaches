import BinomialShift
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {g x y i d a j : ℕ}

def bill (d i : ℕ) := d*(d-1).choose (i-1)
def LaneAt (g i x : ℕ) := i≤x ∧ x≡i [MOD 2^(g+1)]

theorem root_fact (px : i≤x) (pi : 0 < i) (le : i≤d) :
    bill d i*(x-1).choose d =
    (x-i)*((x-1).choose (i-1)*(x-i-1).choose (d-i)) := by
  rcases Nat.eq_or_lt_of_le px with eq|lt
  · subst x;rw [Nat.choose_eq_zero_of_lt (by omega : i-1<d),Nat.sub_self,zero_mul,mul_zero]
  have left := Nat.choose_mul_succ_eq (d-1) (i-1)
  rw [Nat.sub_add_cancel (by omega : 1≤d),show d-(i-1)=d-i+1 by omega] at left
  have right := Nat.add_one_mul_choose_eq (x-i-1) (d-i)
  rw [Nat.sub_add_cancel (by omega : 1≤x-i)] at right
  have H := Nat.choose_mul (n:=x-1) (k:=d) (s:=i-1) (by omega)
  rw [show x-1-(i-1)=x-i by omega,show d-(i-1)=d-i+1 by omega] at H
  rw [bill,mul_comm d, left]
  calc
    _ = (x-1).choose d * d.choose (i-1) * (d-i+1) := by ring
    _ = _ := by rw [H,mul_assoc,←right];ring

theorem bill_pos (pi : 0 < i) (le : i≤d) : 0 < bill d i :=
  Nat.mul_pos (by omega) (Nat.choose_pos (by omega))

theorem negative_one (a : ℕ) : Block.One ((-1:R)^a) := by
  induction a with
  | zero => simp [Block.One]
  | succ a ih =>
    rw [pow_succ]
    exact ih.mul ⟨-1,by ring⟩

theorem lane_factor (h : LaneAt g i x) :
    (2:R)^(g+1)∣(x:R)-i := (cast_same _ _ _).mpr h.2

theorem entry_one (hi : d≤2^(g+1)) (pi : 0 < i) (le : i≤d)
    (h : LaneAt g i x) : Block.One ((x-1).choose (i-1):R) := by
  have A := shift_choose (by omega : i-1<2^(g+1)) (x-1) (i-1)
  have px := h.1
  rw [Nat.cast_sub (by omega : 1≤x),Nat.cast_sub pi,sub_sub_sub_cancel_right,
    Nat.choose_self,Nat.cast_one] at A
  have d := dvd_trans (lane_factor h) A
  rw [pow_succ] at d
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)).mp d

theorem exit_one (hi : d≤2^(g+1)) (pi : 0 < i) (le : i≤d)
    (h : LaneAt g i x) (gt : i<x) :
    Block.One ((x-i-1).choose (d-i):R) := by
  have dv : 2^(g+1) ∣ (x-i-1)+1 := by
    rw [Nat.sub_add_cancel (by omega : 1≤x-i)]
    exact (Nat.modEq_iff_dvd' h.1).mp h.2.symm
  have small : d-i < 2^(g+1) := by omega
  have e := run_one _ _ _ dv small
  rw [run_choose _ _ _ dv small,choose_eq] at e
  have u := (negative_one (d-i)).mul e
  rwa [←mul_assoc,←pow_add,←two_mul,pow_mul,neg_one_sq,one_pow,one_mul] at u

def balance (g x y : ℕ) (a b : R) := (x:R)-y ∣ 2^g*(a-b)

theorem balance.mul {a b c d : R} (p : balance g x y a b) (q : balance g x y c d) :
    balance g x y (a*c) (b*d) := by
  rw [balance,show 2^g*(a*c-b*d) = 2^g*(a-b)*c+2^g*(c-d)*b by ring]
  exact dvd_add (dvd_mul_of_dvd_left p _) (dvd_mul_of_dvd_left q _)

theorem balance.choose (lo : j≤x) (lo' : j≤y) (hi : a<2^(g+1)) :
    balance g x y ((x-j).choose a:R) ((y-j).choose a:R) := by
  have l := shift_choose hi (x-j) (y-j)
  rwa [Nat.cast_sub lo,Nat.cast_sub lo',sub_sub_sub_cancel_right] at l

theorem balance.smooth {f : ℕ → R} (sm : Smooth f) (g x y : ℕ) :
    balance g x y (f x) (f y) :=
  dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) (sm x y)) _

theorem balance.constant (g x y : ℕ) (c : R) : balance g x y c c := by
  simp [balance]

end Window.Many

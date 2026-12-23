import Residues

namespace Window.Turn
open Finset

-- Lists start at the constant coefficient. The sign check walks in
-- the opposite direction and tests every partial Horner value.
abbrev Tape := List ℤ

def value (x : ℤ) : Tape → ℤ
  | [] => 0
  | a::xs => a+x*value x xs

def test (b : ℤ) : Tape → ℤ × Bool
  | [] => (0,true)
  | a::xs =>
    let t := test b xs
    let v := a+b*t.1
    (v,t.2 && decide (0≤v))

def passes (b : ℤ) (xs : Tape) :=
  let t := test b xs
  t.2 && decide (0<t.1)

theorem prefix_monotone {x b : ℤ} (pos : 0≤b) (hi : b≤x) (xs : Tape)
    (h : (test b xs).2=true) :
    0≤(test b xs).1 ∧ (test b xs).1 ≤ value x xs := by
  induction xs with
  | nil => simp [test,value]
  | cons a xs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨l,e⟩ := ih h.1
    exact ⟨h.2,add_le_add le_rfl (mul_le_mul hi e l (pos.trans hi))⟩

theorem above {x b : ℤ} (pos : 0≤b) (hi : b≤x) {xs : Tape} (h : passes b xs=true) :
    0<value x xs := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.trans_le (prefix_monotone pos hi xs h.1).2

def sum (xs ys : Tape) : Tape :=
  List.zipWithAll (fun u v => u.getD 0+v.getD 0) xs ys

def byConst (a : ℤ) (xs : Tape) := xs.map (fun v => a*v)
def minus (xs ys : Tape) := sum xs (byConst (-1) ys)
def times : Tape → Tape → Tape
  | [], _ => []
  | a::xs, ys => sum (byConst a ys) (0::times xs ys)

def power (xs : Tape) : ℕ → Tape
  | 0 => [1]
  | m+1 => times xs (power xs m)

def liftX (d : ℕ) (xs : Tape) := List.replicate d 0 ++ xs

theorem sum_value (x : ℤ) (xs ys : Tape) :
    value x (sum xs ys)=value x xs+value x ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [sum,value]
    | cons b ys ih =>
      change 0+b+x*value x (sum [] ys)=0+(b+x*value x ys)
      rw [ih,value]
      ring
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp [sum,value]
    | cons b ys =>
      change a+b+x*value x (sum xs ys)=a+x*value x xs+(b+x*value x ys)
      rw [ih];ring

theorem const_value (x c : ℤ) (xs : Tape) :
    value x (byConst c xs)=c*value x xs := by
  induction xs with
  | nil => simp [byConst,value]
  | cons a xs ih =>
    change c*a+x*value x (byConst c xs) = c*(a+x*value x xs)
    rw [ih];ring

theorem minus_value (x : ℤ) (xs ys : Tape) :
    value x (minus xs ys)=value x xs-value x ys := by
  rw [minus,sum_value,const_value];ring

theorem times_value (x : ℤ) (xs ys : Tape) :
    value x (times xs ys)=value x xs*value x ys := by
  induction xs with
  | nil => simp [times,value]
  | cons a xs ih =>
    rw [times,sum_value,const_value,value,ih,value]
    ring

theorem power_value (x : ℤ) (xs : Tape) (n : ℕ) :
    value x (power xs n)=value x xs^n := by
  induction n with
  | zero => simp [power,value]
  | succ n ih => rw [power,times_value,ih,pow_succ']

theorem lift_value (x : ℤ) (d : ℕ) (xs : Tape) :
    value x (liftX d xs)=x^d*value x xs := by
  induction d with
  | zero => simp [liftX]
  | succ d ih =>
    rw [liftX,List.replicate_succ,List.cons_append,value,zero_add,←liftX,ih,pow_succ',mul_assoc]

def reversed (d : ℕ) (f : ℕ → ℤ) : Tape := (List.range (d+1)).reverse.map f

theorem reversed_value (x : ℤ) (d : ℕ) (f : ℕ → ℤ) :
    value x (reversed d f)=form d f x := by
  induction d with
  | zero => simp [reversed,value,form]
  | succ d ih =>
    rw [reversed,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.map_cons,value,←reversed,ih,form,form,sum_range_succ _ (d+1),Nat.sub_self,pow_zero,mul_one]
    rw [add_comm (f (d+1)),mul_sum]
    congr 1
    apply sum_congr rfl
    intro i t
    have := mem_range.mp t
    rw [show d+1-i=d-i+1 by omega,pow_succ]
    ring

def original (k : ℕ) := reversed k (coeff k)
theorem original_value (k : ℕ) (x : ℤ) :
    value x (original k)=poly k x := reversed_value x _ _

end Window.Turn

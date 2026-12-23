import Consecutive
import Cleared
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

open Polynomial
open Window.Settling (cleared falling cleared_at)
abbrev Coefs := List ℕ

def ev {q : ℕ} (x : ZMod q) : Coefs → ZMod q
  | [] => 0
  | a::v => a+x*ev x v

def plus : Coefs → Coefs → Coefs
  | [],v => v
  | u,[] => u
  | a::u,b::v => (a+b)::plus u v

def byN (n : ℕ) (v : Coefs) := v.map (n*·)

def times : Coefs → Coefs → Coefs
  | [],_ => []
  | a::u,v => plus (byN a v) (0::times u v)

def same (q : ℕ) : Coefs → Coefs → Bool
  | [],v => v.all (fun n => n%q==0)
  | u,[] => u.all (fun n => n%q==0)
  | a::u,b::v => a%q==b%q && same q u v

variable {q n k z : ℕ} {u v : Coefs}

theorem ev_plus (x : ZMod q) (u v : Coefs) : ev x (plus u v)=ev x u+ev x v := by
  induction u generalizing v with
  | nil => simp [plus,ev]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,ev]
    | cons b v => rw [plus,ev,ev,ev,ih,Nat.cast_add];ring

theorem ev_by (x : ZMod q) (n : ℕ) (v : Coefs) : ev x (byN n v)=n*ev x v := by
  induction v with
  | nil => simp [byN,ev]
  | cons a v ih =>
    rw [show byN n (a::v)=(n*a)::byN n v from rfl,ev,Nat.cast_mul,ih,ev];ring

theorem ev_mul (x : ZMod q) (u v : Coefs) : ev x (times u v)=ev x u*ev x v := by
  induction u with
  | nil => simp [times,ev]
  | cons a u ih => rw [times,ev_plus,ev_by,ev,Nat.cast_zero,ih,ev];ring

theorem ev_zero (x : ZMod q) (h : v.all (fun t => t%q==0)=true) : ev x v=0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [ev,ih h.2,(ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero h.1)]
    ring

theorem ev_equal (x : ZMod q) (h : same q u v=true) : ev x u=ev x v := by
  induction u generalizing v with
  | nil => exact (ev_zero x h).symm
  | cons a u ih =>
    cases v with
    | nil => exact ev_zero x h
    | cons b v =>
      rw [same,Bool.and_eq_true,beq_iff_eq] at h
      rw [ev,ev,(ZMod.natCast_eq_natCast_iff ..).mpr (show a ≡ b [MOD q] from h.1),
        ih h.2]

def fall (q : ℕ) : ℕ → Coefs
  | 0 => [1]
  | k+1 => plus (0 :: fall q k) (byN ((q-1)*k) (fall q k))

def total (q : ℕ) : ℕ → Coefs
  | 0 => [1]
  | k+1 => plus (byN (k+1) (total q k)) (fall q (k+1))

def problem (q k z : ℕ) := plus (total q k) [(q-1)*k.factorial*z]

theorem last_unit (hq : 0<q) : ((↑(q-1)) : ZMod q) = -1 := by
  rw [Nat.cast_sub hq, ZMod.natCast_self,Nat.cast_one,zero_sub]

theorem fall_ok (hq : 0<q) (n k : ℕ) :
    ev (n:ZMod q) (fall q k)=↑((falling k).eval (n:ℤ)) := by
  induction k with
  | zero => simp [fall,ev,falling]
  | succ k ih =>
    rw [fall,ev_plus,ev,ih,ev_by,ih,falling,eval_mul,eval_sub,eval_C,eval_X,Nat.cast_mul,
      last_unit hq]
    push_cast
    ring

theorem total_ok (hq : 0<q) (n k : ℕ) :
    ev (n:ZMod q) (total q k)=↑((cleared k).eval (n:ℤ)) := by
  induction k with
  | zero => simp [total,ev,cleared]
  | succ k ih =>
    rw [total,ev_plus,ev_by,ih,fall_ok hq,cleared,eval_add,eval_mul,eval_C]
    push_cast
    rfl

theorem zero_at (hq : 0<q) (h : ways n k ≡ z [MOD q]) :
    ev (n:ZMod q) (problem q k z)=0 := by
  have a := (ZMod.natCast_eq_natCast_iff ..).mpr h
  rw [problem,ev_plus,total_ok hq,cleared_at,ev,ev,Nat.cast_mul,Nat.cast_mul,last_unit hq]
  push_cast
  rw [a]
  ring

end Window.Signs

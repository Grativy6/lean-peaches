import Escape
namespace Window.FixedPair
open Polynomial Window.Turn

-- An integer combination of u^i v^j. The inputs here are the square
-- fit and its signed excess, of degrees eight and seven respectively.
abbrev Terms := List (ℕ × ℕ × ℤ)

def atPair (u v : ℤ) : Terms → ℤ
  | [] => 0
  | (i,j,a)::ts => a*u^i*v^j+atPair u v ts

def budget (m : ℕ) (ts : Terms) :=
  ts.all fun (i,j,_) => decide (8*i+7*j≤m)

noncomputable def ofTape : Tape → ℤ[X]
  | [] => 0
  | a::ts => C a+X*ofTape ts

noncomputable def substitute (u v : ℤ[X]) : Terms → ℤ[X]
  | [] => 0
  | (i,j,a)::ts => C a*u^i*v^j+substitute u v ts

theorem eval_tape (x : ℤ) (t : Tape) : (ofTape t).eval x=value x t := by
  induction t with
  | nil => simp [ofTape,value]
  | cons a t ih => rw [ofTape,eval_add,eval_C,eval_mul,eval_X,ih,value]

theorem tape_cost (t : Tape) : (ofTape t).natDegree≤t.length-1 := by
  induction t with
  | nil => simp [ofTape]
  | cons a t ih =>
    by_cases empty : t=[]
    · subst t;simp [ofTape]
    have pos := List.length_pos_of_ne_nil empty
    rw [ofTape,List.length_cons]
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C]
    apply max_le (Nat.zero_le _)
    exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

theorem eval_substitute (x : ℤ) (u v : ℤ[X]) (t : Terms) :
    (substitute u v t).eval x=atPair (u.eval x) (v.eval x) t := by
  induction t with
  | nil => simp [substitute,atPair]
  | cons e t ih =>
    obtain ⟨i,j,a⟩ := e
    rw [substitute,atPair,eval_add,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,ih]

theorem degree_sub {u v : ℤ[X]} (a : u.natDegree≤8) (b : v.natDegree≤7)
    {m : ℕ} {t : Terms} (h : budget m t=true) :
    (substitute u v t).natDegree≤m := by
  induction t with
  | nil => simp [substitute]
  | cons e t ih =>
    obtain ⟨i,j,c⟩ := e
    simp only [budget,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [substitute]
    apply (natDegree_add_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) (ih h.2)
    apply le_trans _ h.1
    rw [mul_comm 8,mul_comm 7]
    exact Nat.add_le_add ((natDegree_C_mul_le _ _).trans
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ a)))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ b))

theorem samples_suffice {m : ℕ} {f : ℤ[X]} (deg : f.natDegree < m)
    (h : ∀ x : Fin m, f.eval (x.val:ℤ)=0) : f=0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (f:=fun i : Fin m => (i.val:ℤ)) (fun _ _ e => Fin.ext (Int.ofNat_inj.mp e))
    h (by rwa [Fintype.card_fin])

end Window.FixedPair

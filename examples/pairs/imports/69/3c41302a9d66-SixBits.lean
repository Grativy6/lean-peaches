import Bands

/- Endings at allowance 18. A finite check of the first column of
   each second difference is enough for all rows, by Pascal addition. -/
namespace Six
open Window Window.K Window.Warning Window.Difference

def sums (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 =>
    let (f,c) := sums n k
    let t := (n-k)*f
    (t,t+(k+1)*c)

theorem sums_spec (n k : ℕ) :
    sums n k=(n.descFactorial k,k.factorial*ways n k) := by
  induction k with
  | zero => simp [sums,zero_limit]
  | succ k ih =>
    simp only [sums,ih,increment,to_choose,Nat.descFactorial_succ,mul_add]
    rw [←Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ,
      Nat.factorial_succ]
    ring_nf

def count (n k : ℕ) := (sums n k).2/k.factorial

theorem counted (n k : ℕ) : count n k=ways n k := by
  rw [count,sums_spec]
  exact Nat.mul_div_cancel_left _ (Nat.factorial_pos k)

def base (p k : ℕ) := ((count (p+p) k+count 0 k)%p == (2*count p k)%p)

theorem initial : (List.range 19).all (base 64) = true := by decide +kernel

theorem bend {p : ℕ} (ok : (List.range 19).all (base p) = true) (n k : ℕ) (K : k ≤ 18) :
    ways (n+(p+p)) k + ways n k ≡ 2*ways (n+p) k [MOD p] := by
  induction n generalizing k with
  | zero =>
    have h := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
    simpa only [Nat.zero_add,base,beq_iff_eq,counted,Nat.ModEq] using h
  | succ n ih =>
    cases k with
    | zero => simp [zero_limit,Nat.ModEq]
    | succ k =>
      have rule (m : ℕ) : ways (m+1) (k+1)=ways m (k+1)+ways m k := rfl
      rw [Nat.succ_add,Nat.succ_add,rule (n+(p+p)),rule n,rule (n+p),mul_add,add_add_add_comm]
      exact (ih _ K).add (ih _ (by omega))

def slope (p a : ℕ) := ways (a+p) 18 - ways a 18

theorem step {p : ℕ} (ok : (List.range 19).all (base p) = true) (a t : ℕ) : ways (a+p*t+p) 18 ≡ ways (a+p*t) 18 + slope p a [MOD p] := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero,add_zero,slope,Nat.add_sub_of_le (ways_mono_runs 18 a (a+p) (by omega))]
    exact Nat.ModEq.refl _
  | succ t ih =>
    rw [Nat.mul_succ,←add_assoc]
    apply Nat.ModEq.add_right_cancel' (ways (a+p*t) 18)
    rw [add_assoc _ p p,add_assoc _ (slope p a),add_comm (slope p a)]
    have h := bend ok (a+p*t) 18 (by decide)
    rw [two_mul] at h
    exact h.trans (ih.add_left _)

theorem straight {p : ℕ} (ok : (List.range 19).all (base p) = true) (a t : ℕ) : ways (a+p*t) 18 ≡ ways a 18+t*slope p a [MOD p] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Nat.mul_succ p t,Nat.succ_mul t,←add_assoc a,←add_assoc (ways a 18)]
    exact (step ok a t).trans (ih.add_right (slope p a))

def delta (a : ℕ) := slope 64 a

theorem affine (a t : ℕ) : ways (a+64*t) 18 ≡ ways a 18+t*delta a [MOD 64] :=
  straight initial a t

def levels : List ℕ :=
  [0,1,2,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,0,0,3,1,0,0,1,6,0,0,2,1,0,0,1,2,1,1,6,2,1,1,2,4,1,1,3,2,1,1,2,3,0,0,3,1,0,0,1,4,0,0,2,1,0]
def level (a : ℕ) := levels[a]?.getD 0
def witness (a : ℕ) := a+64*(if a=3 then 14 else if a=4 then 12 else 0)
def guard (a : ℕ) :=
  let e := level a
  let m := 2^(e+1)
  count (witness a) 18 % 2^e == 0 &&
    (e == 6 || (count a 18%m != 0 && count a 18%m == count (a+64) 18%m))

set_option maxHeartbeats 4000000 in
theorem table : (List.range 64).all guard=true := by decide +kernel

end Six

import BitBudget
namespace Window.Scale
open Window.EvenRoot Window.K

-- Keep the factorial on both sides. During a comparison it cancels.
theorem floor_margin (n k : ℕ) (le : k≤n) :
    2*n*n^k ≤ 2*n*n.descFactorial k + k*(k-1)*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := Nat.mul_le_mul_right n (ih (by omega))
    have e := Nat.mul_le_mul_left (2*n*k) (Nat.descFactorial_le_pow n k)
    have fill : n.descFactorial (k+1)+k*n.descFactorial k=n*n.descFactorial k := by
      rw [Nat.descFactorial_succ,←add_mul,Nat.sub_add_cancel (by omega)]
    have shift : (k+1)*(k+1-1)=k*(k-1)+2*k := by
      cases k with
      | zero => decide
      | succ k => simp only [Nat.add_sub_cancel];ring
    rw [shift,pow_succ]
    have q := congrArg (fun a : ℕ => 2*n*a) fill
    linarith only [t,e,q]

theorem lower (n k : ℕ) (p : 0<k) (room : k^2≤n) :
    n^k ≤ 2*(k.factorial*ways n k) := by
  have kn : k≤n := (show k≤k^2 by rw [sq];exact Nat.le_mul_of_pos_right _ p).trans room
  have np : 0<n := p.trans_le kn
  have fee : k*(k-1)≤n := le_trans (Nat.mul_le_mul_left _ (Nat.sub_le k 1))
    (by rwa [←sq])
  have term : n.choose k≤ways n k := by
    rw [formula]
    exact Finset.single_le_sum (f:=fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k.factorial term))
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  apply Nat.le_of_mul_le_mul_left _ np
  have h := floor_margin n k kn
  have c := Nat.mul_le_mul_right (n^k) fee
  linarith only [h,c]

theorem upper (n k : ℕ) (room : 2*k≤n) :
    k.factorial*ways n k ≤ 2*n^k := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih =>
    have h := Nat.mul_le_mul_left (k+1) (ih (by omega))
    have e := Nat.mul_le_mul_right (n^k) room
    have q := Nat.descFactorial_le_pow n (k+1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at q
    rw [increment,standard_choose,mul_add]
    have t : (k+1).factorial*ways n k ≤ n^(k+1) := by
      rw [Nat.factorial_succ,pow_succ]
      linarith only [h,e]
    omega

theorem sharp_spread {n r k b c w : ℕ} (pk : 2≤k) (even : k%2=0) (room : k^2≤n) (le : n≤r)
    (range : r<n*2^w)
    (h : ways n k=2^b) (f : ways r k=2^c) (par : b%2=c%2) :
    c≤b+k*w := by
  have p : 0<k := by omega
  have ok : 2*k≤r := by
    have t := Nat.mul_le_mul_right k pk
    rw [←sq] at t
    omega
  have l := lower n k p room
  have q := upper r k ok
  rw [h] at l
  rw [f] at q
  have u : k.factorial*2^c < k.factorial*2^(b+k*w+2) := by
    calc
      _ ≤ 2*r^k := q
      _ < 2*(n*2^w)^k :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left range p.ne') (by decide)
      _ = 2*(n^k*2^(w*k)) := by rw [mul_pow,pow_mul]
      _ ≤ 2*(2*(k.factorial*2^b)*2^(w*k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)
      _ = _ := by rw [pow_add,pow_add 2 b,mul_comm k w];ring
  have u := Nat.lt_of_mul_lt_mul_left u
  have u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp u
  have e : k*w%2=0 := by rw [Nat.mul_mod,even];simp
  omega

end Window.Scale

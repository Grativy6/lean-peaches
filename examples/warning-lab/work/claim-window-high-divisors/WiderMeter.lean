import ParityLaw
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

-- The denominator q itself is allowed now. The next obstruction is 2q.
theorem wider_mul (N i u : ℕ) (d : 2^u ∣ N) (pos : 0 < i) (lt : i < 2^(u+1)) :
    (i:R)*part (N:R) i = N :=
  part_mul (dvd_trans (small_dvd i u (fun h => lt.not_ge (Nat.le_of_dvd pos h)))
    ((cast_dvd u N).mpr d))

theorem wide_choose (n u r : ℕ) (d : 2^u ∣ n+1) (lt : r < 2^(u+1)) :
    run (n+1) 0 r = (-1:R)^r * (K.choose n r:R) := by
  induction r with
  | zero => simp [run,K.choose]
  | succ i ih =>
    have h := congrArg (fun k : ℕ => (k:R)) (adjacent n i)
    have f := wider_mul _ _ _ d (by omega : 0 < i+1) lt
    push_cast at h
    rw [run,prod_range_succ,Nat.zero_add]
    change run (n+1) 0 i * _ = _
    rw [ih (by omega),pow_succ]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : i+1 ≠ 0) : ((i+1:ℕ):R) ≠ 0)
    push_cast at f ⊢
    linear_combination (-1:R)^i * h - (-1:R)^i * (K.choose n i:R) * f

theorem wide_even (n u j : ℕ) (d : 2^u ∣ n+1) (lt : 2*j < 2^(u+1)) :
    run (n+1) 0 (2*j) = (K.choose n (2*j) : R) := by
  rw [wide_choose n u _ d lt,pow_mul,neg_one_sq,one_pow,one_mul]

theorem wide_count (n u m : ℕ) (d : 2^u ∣ n+1) (lt : 2*m < 2^(u+1)) :
    (ways n (2*m+1):R) = ((n+1:ℕ):R)*meter (n+1) (m+1) := by
  induction m with
  | zero =>
    have z : reciprocal 0 = 1 := by simpa [O] using odd_inv 0
    simp [meter,run,z,one_count]
  | succ m ih =>
    let j := m+1
    have step : (K.choose n (2*j):R)+(K.choose n (2*j+1):R) =
        ((n+1:ℕ):R)*(reciprocal j*(K.choose n (2*j):R)) := by
      have h := congrArg (fun z : ℕ => (z:R)) (adjacent n (2*j))
      push_cast at h
      have odd := odd_inv j
      unfold O at odd
      push_cast
      linear_combination reciprocal j * h -
        ((K.choose n (2*j):R)+(K.choose n (2*j+1):R))*odd
    rw [increment,show 2*(m+1) = 2*m+1+1 by omega,increment n (2*m+1)]
    change ((ways n (2*m+1) + K.choose n (2*j) + K.choose n (2*j+1):ℕ):R) = _
    rw [Nat.cast_add,Nat.cast_add,add_assoc,step,ih (by omega),←mul_add,meter,meter,
      sum_range_succ _ j,wide_even n u j d lt]

def allowance (u r : ℕ) := 2^u + 2*r - 1
def row (u x : ℕ) := 2^u*x - 1
def level (u r x : ℕ) := meter (2^u*x) (2^(u-1)+r)

variable {u r x : ℕ}

theorem row_next (u : ℕ) (pos : 0<x) : row u x+1=2^u*x :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) pos)

theorem open_count (high : 1≤u) (cap : 2*r≤2^u) (pos : 0<x) :
    (ways (row u x) (allowance u r):R) = 2^u*(x:R)*level u r x := by
  let m := 2^(u-1)+r-1
  have e : 2^u=(2:ℕ)*2^(u-1) := by rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel high]
  have b := Nat.two_pow_pos (u-1)
  have mk : allowance u r = 2*m+1 := by unfold allowance m;omega
  have d : 2^u∣row u x+1 := by rw [row_next _ pos];exact dvd_mul_right _ _
  have h := wide_count _ _ m d (by rw [Nat.pow_succ];unfold m;omega)
  rw [mk,h,row_next _ pos,show m+1=2^(u-1)+r by unfold m;omega,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,level]

theorem level_zero (u x : ℕ) (lo : 1≤u) : level u 0 x = sound (u-1) x := by
  simp only [level,sound,highWave,meter,wave,Nat.sub_add_cancel lo,zero_add,mul_zero,add_zero]

theorem one_anchor (high : 1≤u) (cap : 2*r≤2^u) :
    (2:R)^u*level u r 1=2^(2^u-1) := by
  have h := open_count high cap (by decide : 0<1)
  rw [saturated _ _ (by unfold row allowance;rw [mul_one];omega),
    Nat.cast_one,mul_one,Nat.cast_pow,Nat.cast_ofNat,row,mul_one] at h
  exact h.symm

end Window.High

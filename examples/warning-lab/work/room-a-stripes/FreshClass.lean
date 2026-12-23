import OnePair
import ValueCover

noncomputable section
namespace Stripes.Frequency
open Density Window.Settling Polynomial

variable {b e a d c h l r k n t H : ℕ}

/-- Turn a finite quadratic and its two constant children into
    the actual symbols at every allowance in the input class. -/
theorem seed_from_test (test : testClass b e a d c h l r) (rem : k%2^e=b)
    (lo : a < 2^d) (first : a ≤ c) (only : c < a+2^d) :
    Seed k a d ∧ symbol k (a+2^d) (d+1)=1 := by
  simp only [testClass,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨small,parent⟩,left⟩,right⟩,p⟩,q⟩,s⟩ := test
  have k0 : 2^e*(k/2^e)+b=k := by rw [←rem,Nat.div_add_mod]
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  obtain ⟨pr,P⟩ := transfer dv (quadratic_layer parent) p
  obtain ⟨lr,L⟩ := transfer dv (unit_layer (unit_digit left)) q
  obtain ⟨rr,R⟩ := transfer dv (unit_layer (unit_digit right)) s
  rw [k0] at pr P lr L rr R
  have short : c ≤ k := by omega
  have low : a < 2^(d+1) := by rw [pow_succ];omega
  have high : a+2^d < 2^(d+1) := by rw [pow_succ];omega
  have p := same_symbol lo pr short
  have l := same_symbol low lr short
  have r := same_symbol high rr short
  have cp : samples c a d=1 := by
    rw [samples,ite_eq_left first,rank,Nat.div_eq_of_lt (by omega)]
  have cl : samples c a (d+1)=1 := by
    rw [samples,ite_eq_left first,rank,Nat.div_eq_of_lt (by rw [pow_succ];omega)]
  have cr : samples c (a+2^d) (d+1)=0 := by rw [samples,ite_eq_right (by omega)]
  rw [P,cp] at p
  rw [L,cl] at l
  rw [R,cr] at r
  have sp := symbol_eq (k:=k) lo
  have sl := symbol_eq (k:=k) low
  have sr := symbol_eq (k:=k) high
  exact ⟨⟨lo,by omega,by omega⟩,by omega⟩

theorem eval_word (rem : n%2^d=a) (k : ℕ) :
    (disk k a d).eval ((n/2^d:ℕ):ℤ)=k.factorial*(Window.K.ways n k:ℤ) := by
  have base : (a:ℤ)+2^d*((n/2^d:ℕ):ℤ)=n := by
    exact_mod_cast (show a+2^d*(n/2^d)=n by rw [← rem,Nat.mod_add_div])
  rw [disk,onDisk,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,base,cleared_at]

theorem order_at_power (empty : size k a d=0) (rem : n%2^d=a)
    (power : Window.K.ways n k=2^t) : order k a d = vf k+t := by
  have layer := disk_layer k a d
  rw [empty] at layer
  have z := unit_eval layer (n/2^d)
  rw [eval_word rem,power,Nat.cast_pow,Nat.cast_ofNat] at z
  exact z.unique ((factorial_order k).mul (OrderTwo.pow t))

theorem order_at_sample (d : ℕ) (le : a ≤ k) : order k a d ≤ vf k+a := by
  have dv := (C_dvd_iff_dvd_coeff _ _).mp (disk_layer k a d).divides 0
  rw [disk,Stripes.Tree.constant,cleared_at,Window.K.saturated _ _ le,
      Nat.cast_pow,Nat.cast_ofNat] at dv
  exact ((factorial_order k).mul (OrderTwo.pow a)).le dv

theorem row_monotone (b : ℕ) (le : a ≤ n) : Window.K.ways a b ≤ Window.K.ways n b := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    cases b with
    | zero => simp [Window.K.zero_limit]
    | succ b =>
      change _ ≤ Window.K.ways i (b+1) + Window.K.ways i b
      omega

theorem too_many (pos : 0 < a) (le : a ≤ k) (many : a+8 ≤ n) :
    2^(a+2) < Window.K.ways n k := by
  have step (i : ℕ) : 2^a+i*2^(a-1) ≤ Window.K.ways (a+i) k := by
    induction i with
    | zero => simp [Window.K.saturated _ _ le]
    | succ i ih =>
      have more := row_monotone (k-1) (show a-1 ≤ a+i by omega)
      rw [Window.K.saturated _ _ (by omega : a-1 ≤ k-1)] at more
      have go : Window.K.ways (a+(i+1)) k =
          Window.K.ways (a+i) k + Window.K.ways (a+i) (k-1) := by
        cases k with
        | zero => omega
        | succ k => rfl
      rw [go,Nat.succ_mul]
      omega
  apply lt_of_lt_of_le _ ((step 8).trans (row_monotone _ many))
  have factor : 2^a = 2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  rw [pow_add,factor]
  have := Nat.two_pow_pos (a-1)
  omega

theorem no_power (seed : Seed k a d) (right : symbol k (a+2^d) (d+1)=1)
    (large : 4 ≤ d) (pos : 0 < a) (only : k < a+2^d)
    (late : k < n) (rem : n%2^d=a) : Window.K.ways n k ≠ 2^t := by
  have lo := seed.1
  have le := (seed_small seed).1
  have sp : samples k a d=1 := by
    rw [samples,ite_eq_left le,rank,Nat.div_eq_of_lt (by omega)]
  have p : size k a d=2 := by
    have eq := symbol_eq (k:=k) lo
    rw [seed.2.1,sp] at eq
    omega
  have sum := (paid_seed seed right).1
  change size k a d-(size k a (d+1)+size k (a+2^d) (d+1))=2 at sum
  have budget := allocated k a d
  have ord := order_at_sample d le
  have low : n%2^(d+1)%2^d=a :=
    (Nat.mod_mod_of_dvd n (pow_dvd_pow _ (by omega : d ≤ d+1))).trans rem
  have small := Nat.mod_lt n (Nat.two_pow_pos (d+1))
  rw [pow_succ] at small
  intro power
  have upper : t ≤ a+2 := by
    by_cases bit : n%2^(d+1)<2^d
    · rw [Nat.mod_eq_of_lt bit] at low
      have := order_at_power (by omega : size k a (d+1)=0) low power
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2^d ≤ n%2^(d+1)),Nat.mod_eq_of_lt (by omega)] at low
      have := order_at_power (by omega : size k (a+2^d) (d+1)=0)
        (by omega : n%2^(d+1)=a+2^d) power
      omega
  have wide := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have tall : 2^d ≤ n := by
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at rem
    omega
  have := Nat.mod_le (n-2^d) (2^d)
  rw [Nat.mod_eq_sub_mod tall] at rem
  exact (not_le.mpr (too_many pos le (by omega : a+8 ≤ n)))
    (power.trans_le (Nat.pow_le_pow_right (by decide) upper))

theorem no_power_left (seed : Seed k a d) (large : 4 ≤ d)
    (pos : 0 < a) (next : d < H) (only : k < a+2^H)
    (late : k < n) (rem : n%2^H=a) : Window.K.ways n k ≠ 2^t := by
  have lo := seed.1
  have le := (seed_small seed).1
  have small : a < 2^(d+1) := by rw [pow_succ];omega
  have safe := low_forever small (by omega) seed.2.2 next
  have bound := small.trans_le (Nat.pow_le_pow_right (by decide) next)
  have sp : samples k a H=1 := by
    rw [samples,ite_eq_left le,rank,Nat.div_eq_of_lt (by omega)]
  have val := symbol_eq (k:=k) bound
  have z : size k a H=0 := by omega
  have eq := order_at_power z (Nat.mod_eq_of_lt bound) (Window.K.saturated _ _ le)
  intro power
  have o := order_at_power z rem power
  have wide := Nat.pow_le_pow_right (by decide : 0 < 2) (large.trans next.le)
  have tall : 2^H ≤ n := by
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at rem
    omega
  have := Nat.mod_le (n-2^H) (2^H)
  rw [Nat.mod_eq_sub_mod tall] at rem
  exact (not_le.mpr (too_many pos le (by omega : a+8 ≤ n)))
    (power.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

end Stripes.Frequency

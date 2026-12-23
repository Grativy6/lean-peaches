import SameFraction
import CentralDifference

namespace Stripes.Three

/-- Reciprocal product test after clearing the odd denominator. -/
def bucket (p i : ℕ) : ℤ := (-1:ℤ)^i * (((2^(p-1)-1:ℕ).choose i):ℤ)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem first_bin : ∀ i : Fin 8, (bucket 4 i.val % 16 = 9 ↔ i.val=1) := by
  decide +kernel

theorem refined_bin : ∀ i : Fin 64, (bucket 7 i.val % 128 = 73 ↔ i.val=11) := by
  decide +kernel

theorem center_unit : ((63:ℕ).choose 31)^2%128=73 := by decide +kernel

theorem twice_middle (m : ℕ) :
    (m+1)*(2*(m+1)).choose (m+1)=2*(2*m+1)*(2*m).choose m := by
  have eq := Nat.add_one_mul_choose_eq (2*m) m
  have pair : (2*m+1).choose (m+1)=(2*m+1).choose m := by
    simpa [show 2*m+1-m=m+1 by omega] using
      (Nat.choose_symm (by omega : m ≤ 2*m+1))
  rw [show 2*(m+1)=2*m+1+1 by omega,Nat.choose_succ_succ,pair]
  rw [pair] at eq
  rw [mul_assoc 2 (2*m+1),eq]
  ring

/-- Squared form of the elementary central-mass lower bound
    P(X=m)>0.79/sqrt(2m). -/
theorem center_large {m : ℕ} (base : 16 ≤ m) :
    6241*4^(2*m) < 10000*(2*m)*((2*m).choose m)^2 := by
  induction m,base using Nat.le_induction with
  | base => decide
  | succ n ge ih =>
    have sq := congrArg (fun x : ℕ => x^2) (twice_middle n)
    apply Nat.lt_of_mul_lt_mul_left (a:=n+1)
    rw [show 2*(n+1)=2*n+2 by omega,pow_add]
    have lower := Nat.mul_lt_mul_of_pos_left ih (show 0 < (n+1)*16 by omega)
    rw [show 2*n+2=2*(n+1) by omega]
    nlinarith only [lower,sq,Nat.zero_le (((2*n).choose n)^2)]

theorem step_cost {m s : ℕ} (lt : s < m) :
    m*(2*m).choose (m-s) ≤ m*(2*m).choose (m-(s+1))+(2*s+1)*(2*m).choose m := by
  have recu := Nat.choose_succ_right_eq (2*m) (m-(s+1))
  rw [show m-(s+1)+1=m-s by omega,show 2*m-(m-(s+1))=m+s+1 by omega] at recu
  have small : (2*m).choose (m-s) ≤ (2*m).choose m := by
    simpa using Nat.choose_le_middle (m-s) (2*m)
  have mono : (2*m).choose (m-(s+1)) ≤ (2*m).choose (m-s) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+s+1)
    rw [← recu]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := Nat.mul_le_mul_left (2*s+1) small
  have h1 := Nat.mul_le_mul_left (s+1) mono
  have h2 := congrArg (fun z => (2*m).choose (m-s)*z) (Nat.sub_add_cancel lt.le)
  nlinarith only [recu,h,h1,h2]

theorem middle_floor {m s : ℕ} (le : s ≤ m) :
    m*(2*m).choose m ≤ m*(2*m).choose (m-s)+s^2*(2*m).choose m := by
  induction s with
  | zero => simp
  | succ i ih =>
    have x := step_cost le
    have := ih (by omega)
    nlinarith only [x,this]

theorem interior {m s : ℕ} (base : 16 ≤ m) (near : 2*s^2 ≤ m) :
    (2*m).choose m ≤ 2*(2*m).choose (m-s) := by
  have fit : s ≤ m := by nlinarith
  have bound := middle_floor fit
  have cost := Nat.mul_le_mul_right ((2*m).choose m) near
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
  nlinarith only [bound,cost]

theorem one_bin_wide {m s n : ℕ} (base : 16 ≤ m) (near : 2*s^2 ≤ m)
    (narrow : 16*m ≤ (2^n)^2) :
    2^(2*m) < 2^n*(2*m).choose (m-s) := by
  have high := center_large base
  have low := interior base near
  have room := Nat.mul_le_mul_right (((2*m).choose (m-s))^2) narrow
  have bound := Nat.mul_le_mul_left (10000*(2*m)) (Nat.pow_le_pow_left low 2)
  have ht := lt_of_lt_of_le high bound
  by_contra! bad
  have rev := Nat.pow_le_pow_left bad 2
  rw [mul_pow,← pow_mul 2 (2*m) 2,mul_comm (2*m) 2,pow_mul 2 2,
      show (2:ℕ)^2=4 by decide] at rev
  nlinarith only [ht,room,rev,Nat.zero_le (4^(2*m))]

theorem row_jump {J x y : ℕ} (lt : x < y) :
    Window.K.ways J x + J.choose y ≤ Window.K.ways J y := by
  have inc (i : ℕ) (le : x ≤ i) : Window.K.ways J x ≤ Window.K.ways J i := by
    induction i,le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [Lift.extra];omega
  cases y with
  | zero => omega
  | succ i =>
    rw [Lift.extra]
    exact Nat.add_le_add_right (inc i (by omega)) _

/-- Two distinct lower-half inputs cannot both meet the same
    cancellation once the high blocks agree and the later binomial
    coefficient exceeds one bin. -/
theorem at_most_one {x y s m g q t n a b N L : ℕ}
    (base : 16 ≤ m) (lo : x ≤ y) (middle : y=m-s) (near : 2*s^2 ≤ m)
    (narrow : 16*m ≤ (2^n)^2) (fit : n+1 ≤ q) (shift : g+2*m=q)
    (pa : a+2*m=x+2^g*Window.K.ways (2*m) x)
    (pb : b+2*m=y+2^g*Window.K.ways (2*m) y) (top : b < 2^q)
    (high : OrderTwo (q+t) N)
    (same : N ≡ L [MOD 2^(q+(t+(n+1)))])
    (left : (2:ℤ)^(t+(n+1)) ∣ column N q a + 2^t)
    (right : (2:ℤ)^(t+(n+1)) ∣ column L q b + 2^t) : x=y := by
  by_contra ne
  have gain := Nat.mul_le_mul_left (2^g) (row_jump (J:=2*m) (show x<y by omega))
  rw [mul_add] at gain
  have small := separation high (by omega : a ≤ b) top (by omega) fit same left right
  have bound := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos n)
  rw [← pow_add,show n+(q-(n+1)+1)=q by omega] at bound
  have wide := Nat.mul_lt_mul_of_pos_left (one_bin_wide base near narrow) (Nat.two_pow_pos g)
  rw [← pow_add,shift,← middle,← mul_assoc,mul_comm (2^g) (2^n),mul_assoc] at wide
  have limit := Nat.mul_le_mul_left (2^n)
    (show 2^g*(2*m).choose y ≤ b-a by omega)
  omega

end Stripes.Three

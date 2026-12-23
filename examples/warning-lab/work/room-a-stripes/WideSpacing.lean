import PoleReturn
import SlideBudget

noncomputable section
namespace Stripes.Stride
open Slide Frequency Phase

variable {b m L w R J H e z n g v t a : ℕ}

/-- L measures the largest multiplier. Only differences within a
    group of multipliers are restricted to w bits. -/
structure Limits (b m L w R J H e z n g v : ℕ) : Prop where
  narrow : w ≤ L
  width : L+w+8*e ≤ m
  cap : R=m+L+1
  cost : H=(2*n+2)*m
  length : J=H+R
  depth : z+w+3*e=m
  many : n=6*b+2
  high : 2*J < 2^g
  paid : v=b+1+g*b
  lower : b+1+g*b+2*g ≤ e
  old : 1+(b+1)*horizon b ≤ e
  slope : slopeOrder b < (e:ℤ)
  large : 100 ≤ e
  enough : 100*e ≤ m

theorem price (h : Limits b m L w R J H e z n g v) :
    2*m ≤ H ∧ H=2*(n*m)+2*m := by
  rw [h.cost,add_mul,mul_assoc]
  omega

theorem width_bound (h : Limits b m L w R J H e z n g v) :
    b*(R+L+5)+1+3*e ≤ z*n := by
  obtain ⟨small,room,cap,_,_,deep,many,_,_,_,_,_,large,enough⟩ := h
  have hi : R+L+5 ≤ 6*z := by omega
  have pay : 1+3*e ≤ 2*z := by omega
  have bound := Nat.mul_le_mul_left b hi
  rw [many]
  nlinarith only [pay,bound]

theorem allowance (h : Limits b m L w R J H e z n g v) :
    Budget b m L R J H e z n := by
  have rich := width_bound h
  obtain ⟨twice,value⟩ := price h
  obtain ⟨small,width,cap,cost,len,depth,many,high,_,low,_,slope,large,enough⟩ := h
  have higher := high.trans_le (Nat.pow_le_pow_right (by decide) (by omega : g ≤ e))
  have total : z*n+n*L ≤ H := by
    rw [mul_comm z,← mul_add]
    have bound := Nat.mul_le_mul_left n (by omega : z+L ≤ m+m)
    rw [mul_add n m m] at bound
    omega
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,total,rich,by omega,by omega⟩

theorem local_budget (h : Limits b m L w R J H e z n g v) :
    Budget b m w R J H e z n := by
  obtain ⟨start,narrow,tail,deep,pos,many,total,cost,old,last⟩ := Stride.allowance h
  exact ⟨start,narrow,tail,deep,pos,many,
    le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h.narrow)) total,
    le_trans (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (by have := h.narrow;omega)) le_rfl) le_rfl) cost,old,last⟩

theorem steps (h : Limits b m L w R J H e z n g v) :
    Depth b m w R H e z (m-e) (m-2*e) (2*m-6*e) := by
  have big := (price h).1
  have cheap : horizon b ≤ e := by
    have := Nat.mul_le_mul_right (horizon b) (show 1 ≤ b+1 by omega)
    have := h.old
    omega
  obtain ⟨_,width,cap,_,_,depth,_,_,_,_,old,_,large,enough⟩ := h
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem exclude_samples (start : b ≤ J) (small : J < 2^g)
    (cost : ∀ i ≤ J, Window.K.ways i b < 2^v)
    (deep : b+2*g < e) (gap : v+2*g ≤ e) (large : e ≤ m)
    (rich : m ≤ H) (room : R+(v+2*g) ≤ 2*m)
    (read : Reading b m R J H a t) : Clear a J e := by
  let k := row b m t
  have init : b ≤ k := Nat.le_add_right _ _
  have dv : 2^m ∣ k-b := by simp [k,row]
  intro i le close
  have near := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ e)) close
  have old := old_sample le read.above small start init
    (dvd_trans (pow_dvd_pow _ (by omega : e ≤ m)) dv) (by omega) near read.hit
  have live : b < row b m t := (old.trans (le.trans_lt read.above)).trans_le read.inside
  have far := move_far read.above le small old live dv large (cost i le) gap near read.hit rich
  have eq := retain read.above le small old live dv far.1 far.2 (gap.trans large) read.hit rich
  exact stepped_out old (le.trans_lt read.above) read.inside read.top room eq

theorem under (h : Limits b m L w R J H e z n g v)
    (read : Reading b m R J H a t) : Clear a J e := by
  have rich := (price h).1
  have start := (allowance h).start
  obtain ⟨_,width,cap,_,_,_,_,hi,paid,low,_,_,large,enough⟩ := h
  have small : J < 2^g := by omega
  have cost (i : ℕ) (le : i ≤ J) : Window.K.ways i b < 2^v := by
    apply lt_of_le_of_lt (ways_bound b (le.trans_lt small))
    rw [paid,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  exact exclude_samples start small cost (by omega) (by omega)
    (by omega) (by omega) (by omega) read

end Stripes.Stride

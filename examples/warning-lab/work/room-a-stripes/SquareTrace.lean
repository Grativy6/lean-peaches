import LargeNeighbourhood

/- The first interval proof keeps only an inequality about the
   multiplier. Here keep its exact quotient and sample as well.
   Both required sums come from the same seed. -/
noncomputable section
namespace Stripes.SquareTest
open Slide Stride Expansion Center
open Window.K (ways)
open Window.Roots (places)

variable {a b i m p q k t v g J H R : ℕ}

def lastIndex (p : ℕ) := 2^(p+3)-2

structure Trace (m q b t a i z u : ℕ) : Prop where
  late : 28 ≤ m
  small : b ≤ 1
  upper : q ≤ m.log2
  lower : 2 ≤ q
  nz : 0 < z
  nu : 0 < u
  form : t=length m*z+u
  new : b < i
  short : i < 2^(m.log2+1)
  inside : i ≤ lastIndex m.log2
  away : lastIndex m.log2 < a
  top : a ≤ row b m t
  address : ways i b*(a-i) = 2^(m+i)*u
  size : 2^i*u < ways i b*t
  gap : (2:ℤ)^m ∣ (a:ℤ)-i
  long : High ((a:ℚ)-i) ((m:ℤ)+i-(m.log2+1:ℕ))
  localSum : High (shortMoment (row b m t) a (4*m-q+2)) (↑(2*m:ℕ))
  sharedSum : High (shortMoment (row b m t) a (lastIndex m.log2)) (↑(2*m:ℕ))

theorem quotient (low : p ≤ m) (new : b < i) (above : i < a)
    (inside : a ≤ row b m t)
    (paid : (2:ℤ)^(2*m+i-p) ∣
      (ways i b:ℤ)*((a:ℤ)-i)-2^i*((row b m t:ℤ)-b)) :
    ∃ z u : ℕ, 0 < z ∧ 0 < u ∧ t = 2^(m-p)*z+u ∧
      ways i b*(a-i)=2^(m+i)*u ∧ 2^i*u < ways i b*t := by
  have top : a-i < 2^m*t := by unfold row at inside;omega
  have strict : ways i b*(a-i) < 2^(m+i)*t := by
    rw [add_comm m i,pow_add,mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left top (Window.K.positive i b))
      (Nat.mul_le_mul_right _ (row_size new.le))
  have diff : 2^(m+i)*2^(m-p) ∣ 2^(m+i)*t-ways i b*(a-i) := by
    rw [← pow_add,show m+i+(m-p)=2*m+i-p by omega]
    have high := dvd_neg.mpr paid
    rw [neg_sub,← Nat.cast_sub above.le,show (row b m t:ℤ)-b=↑(2^m*t:ℕ) by
      simp [row],← Nat.cast_mul,show (2:ℤ)^i=↑((2:ℕ)^i) by norm_cast,← Nat.cast_mul,
      ← mul_assoc,← pow_add,add_comm i m] at high
    rw [← Nat.cast_sub strict.le] at high
    exact_mod_cast high
  obtain ⟨z,eq⟩ := diff
  have combined : 2^(m+i)*t = 2^(m+i)*(2^(m-p)*z)+ways i b*(a-i) := by
    rw [← mul_assoc,← eq,Nat.sub_add_cancel strict.le]
  have pos := Nat.mul_pos (Window.K.positive i b) (by omega : 0 < a-i)
  have greater : 2^(m-p)*z < t := Nat.lt_of_mul_lt_mul_left
    (show 2^(m+i)*(2^(m-p)*z) < 2^(m+i)*t by omega)
  have nz : 0 < z := by by_contra! bad;rw [Nat.eq_zero_of_le_zero bad,mul_zero] at eq;omega
  refine ⟨z,t-2^(m-p)*z,nz,by omega,by omega,?_,?_⟩
  · rw [Nat.mul_sub (2^(m+i)),combined,add_tsub_cancel_left]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  rw [← mul_assoc,← pow_add,Nat.mul_sub,combined,add_tsub_cancel_left]
  have bound := Nat.mul_lt_mul_of_pos_left top (Window.K.positive i b)
  rwa [mul_left_comm (ways i b)] at bound

theorem get_sample (late : 28 ≤ m) (small : b ≤ 1)
    (lo : 2 ≤ q) (hi : q ≤ m.log2) (fit : t ≤ 2^(m-q+1))
    (start : b ≤ J) (limit : J+1 < 2^(m.log2+3)) (early : m ≤ H)
    (read : Reading b m R J H a t)
    (near : ¬ Clear a J (3*(m.log2+3))) :
    ∃ i z u : ℕ, 2^q ≤ i ∧ i < 2^(m.log2+1) ∧ i ≤ J ∧
      0 < z ∧ 0 < u ∧ t=length m*z+u ∧ ways i b*(a-i)=2^(m+i)*u ∧
      2^i*u < ways i b*t ∧ (2:ℤ)^m ∣ (a:ℤ)-i ∧
      Center.High ((a:ℚ)-i) ((m:ℤ)+i-(m.log2+1:ℕ)) := by
  let p := m.log2
  let g := p+3
  let k := row b m t
  have pos : 4 ≤ p := (covers late).1
  have deep : 4*g ≤ m := (covers late).2
  have cap : p < m := by unfold g at deep;omega
  have digits : m < 2^(p+1) := Nat.lt_log2_self
  have high : q ≤ p := hi
  have top : k-b ≤ 2^(2*m-(q-1)) := by
    rw [show k=b+2^m*t from rfl,Nat.add_sub_cancel_left,
      show 2*m-(q-1)=m+(m-q+1) by omega,pow_add]
    exact Nat.mul_le_mul_left _ fit
  have live : b ≤ k := Nat.le_add_right _ _
  have dv : 2^m ∣ k-b := by simp [k,row]
  unfold Clear at near
  push Not at near
  obtain ⟨i,le,close⟩ := near
  have same := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ (3*g))) close
  have short : J < 2^g := by change J+1 < 2^g at limit;omega
  have new := old_sample le read.above short start live
    (dvd_trans (pow_dvd_pow _ (by omega : 3*g ≤ m)) dv)
    (by unfold g;omega : b+2*g < 3*g) same read.hit
  have above := le.trans_lt read.above
  have full : b < k := new.trans (above.trans_le read.inside)
  obtain ⟨u,lt,cost,ti,refined⟩ := precise read.above le short new full dv (by omega)
    (short_row small limit i le) same read.hit early
  have paid : (2:ℤ)^(m+i-u) ∣ (a:ℤ)-i := by
    rw [← Moments.high_int,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact refined.of_le (by omega)
  have startAt := dvd_trans (pow_dvd_pow _ (by omega : m ≤ m+i-u)) paid
  have pay : 2^(m+i-u) ∣ a-i := by
    rw [← Nat.cast_sub above.le] at paid
    exact_mod_cast paid
  have inside : a ≤ k := read.inside
  have size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd (by omega : 0 < a-i) pay).trans_lt
      ((by omega : a-i < k-b).trans_le top))
  have highIndex : i < 2^(p+1) := by
    by_contra! big
    have := stays_above small (by omega : 2 ≤ p+1) big cost
    omega
  have test (r : ℕ) (old : 1 ≤ r) (past : r < m) (below : i < 2^(r+1)) :=
    corrected read.above le short small new full dv (by omega) old past below cost
      startAt refined read.hit early
  have lowIndex : 2^q ≤ i := by
    by_contra! shortIndex
    have exactAt := test (q-1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)])
    exact no_room new above inside (row_size new.le) (by omega) top exactAt
  have ord := (low_price small cost).trans
    ((Nat.log_mono_right (show i+1 ≤ 2^(p+1) by omega)).trans (Nat.log_pow (by decide) _).le)
  obtain ⟨z,w,nz,nw,eq,link,width⟩ :=
    quotient cap.le new above read.inside (test p (by omega) cap highIndex)
  exact ⟨i,z,w,lowIndex,highIndex,le,nz,nw,eq,link,width,startAt,
    refined.of_le (by change u ≤ m.log2+1 at ord;omega)⟩

theorem witness (late : 28 ≤ m) (small : b ≤ 1)
    (lo : 2 ≤ q) (hi : q ≤ m.log2) (fit : t ≤ 2^(m-q+1))
    (short : (places (row b m t)).card ≠ row b m t) : ∃ a i z u, Trace m q b t a i z u ∧ 2^q ≤ i := by
  let k := row b m t
  let p := m.log2
  let g := p+3
  let R := 2*m-q+2
  let H := 2*m
  let J := H+R
  have pos : 4 ≤ p := (covers late).1
  have deep : 4*g ≤ m := (covers late).2
  have low : p ≤ m := by unfold g at deep;omega
  have high : m < 2^(p+1) := Nat.lt_log2_self
  have upper : 4*m+1 < 2^g := by
    rw [show g=2+(p+1) by unfold g;omega,pow_add]
    omega
  have base : b < 2^m := lt_of_le_of_lt (by omega : b ≤ m) Nat.lt_two_pow_self
  have cap : row b m t-b ≤ 2^(2*m-q+1) := by
    rw [row,Nat.add_sub_cancel_left,show 2*m-q+1=m+(m-q+1) by omega,pow_add]
    exact Nat.mul_le_mul_left _ fit
  have top : k < 2^R := by
    have pow : 2 ≤ 2^(2*m-q+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2*m-q+1)
    unfold R k
    rw [pow_succ]
    omega
  have limit : J+1 < 2^g := by unfold J H R;omega
  have start : b ≤ J := by unfold J H;omega
  have failed : k-(places k).card ≠ b-(places b).card := by
    have full := (Mass.small_original small).1
    have := Density.root_cap k
    change (places k).card ≠ k at short
    omega
  have rem : k%2^m=b := by rw [show k=b+2^m*t from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base]
  obtain ⟨x,i,big,old,seed⟩ := later_seed small rem
    (by omega : 2*(g+3) < m) (by omega) (by rw [small_horizon small];omega)
    (by omega : 2+(g+1) ≤ g+3) failed
  rw [pow_succ] at big
  have under : J < x := by omega
  have inside := (Frequency.seed_small seed).1
  have bound := (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) R).le
  have close := (Nat.log_mono_right inside).trans bound
  have read : Reading b m R J H x t := by
    have initial := Seeds.seed_precision (by omega) seed
    refine ⟨under,inside,top,Slide.truncate under inside bound (by unfold J;omega) ?_⟩
    have : 2*(H+R) < 2^g*2 := by unfold J at limit;omega
    exact initial.of_le (by omega)
  have long : lastIndex p+1 < 2^g := by
    rw [lastIndex,show p+3=g from rfl]
    omega
  have extended : High (shortMoment k x (lastIndex p)) H := by
    have initial := Seeds.seed_precision (by omega) seed
    have pass : H+R ≤ lastIndex p+1 := by
      unfold J at limit
      rw [lastIndex,show p+3=g from rfl]
      omega
    refine Slide.truncate (by omega) inside bound pass ?_
    have : 2*(H+R) < 2^g*2 := by unfold J at limit;omega
    exact initial.of_le (by omega)
  have near : ¬Clear x J (3*(m.log2+3)) :=
    fun safe => away small start limit deep (by omega) (by unfold H;omega)
      (by unfold R H;omega) (by unfold J;omega) safe read
  obtain ⟨j,z,u,lower,upper,insideJ,nz,nu,form,off,price,matchN,dist⟩ :=
    get_sample late small lo hi fit start limit (by unfold H;omega) read near
  have new : b < j := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    omega
  refine ⟨x,j,z,u,⟨late,small,hi,lo,nz,nu,form,new,upper,?_,?_,inside,
      off,price,matchN,dist,?_,extended⟩,lower⟩
  · change j ≤ lastIndex p
    rw [lastIndex,show p+3=g from rfl]
    omega
  · change lastIndex p < x
    omega
  · have eq : 4*m-q+2=J := by unfold J H R;omega
    rw [eq]
    exact read.hit

end Stripes.SquareTest

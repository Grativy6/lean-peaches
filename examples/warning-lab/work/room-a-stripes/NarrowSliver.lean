import ThresholdBits

noncomputable section
namespace Stripes.Expansion
open Slide Stride Window.Roots

variable {a b i m p q k t v g J H R : ℕ}

def length (m : ℕ) := 2^(m-m.log2)

def Necessary (m q t : ℕ) : Prop :=
  2^q+q ≤ m ∧ ∃ z u : ℕ, 0 < z ∧ 0 < u ∧ t=length m*z+u ∧
    2^(2^q)*u < (2^q+1)*t

theorem restricted (late : 28 ≤ m) (small : b ≤ 1)
    (lo : 2 ≤ q) (hi : q ≤ m.log2) (fit : t ≤ 2^(m-q+1))
    (start : b ≤ J) (limit : J+1 < 2^(m.log2+3)) (early : m ≤ H)
    (read : Reading b m R J H a t)
    (near : ¬ Clear a J (3*(m.log2+3))) : Necessary m q t := by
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
  have mark := stays_above small lo lowIndex cost
  obtain ⟨z,w,nz,nw,eq,smallValue⟩ :=
    discrete_difference cap.le new above read.inside (test p (by omega) cap highIndex)
  refine ⟨by omega,z,w,nz,nw,eq,?_⟩
  have first := smallValue.trans_le (Nat.mul_le_mul_right _ (size_zero_one small))
  have step := Nat.mul_le_mul_right t (ratio lowIndex)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  calc
    _ = 2^(2^q)*(2^i*w) := by ring
    _ < 2^(2^q)*((i+1)*t) := Nat.mul_lt_mul_of_pos_left first (Nat.two_pow_pos _)
    _ = (i+1)*2^(2^q)*t := by ring
    _ ≤ (2^q+1)*2^i*t := step
    _ = _ := by ring

end Stripes.Expansion

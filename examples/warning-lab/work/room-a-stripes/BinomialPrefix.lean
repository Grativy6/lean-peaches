import Borrow

namespace Stripes.Three
open Lift

variable {q t N a b s i u : ℕ}

/-- Each increment of C(N+i,2^q) within a block has an exact order. -/
def column (N q i : ℕ) : ℤ := ((N+i).choose (2^q):ℤ)

theorem column_order (high : OrderTwo (q+t) N) (lt : i < 2^q) :
    OrderTwo t (column N q i) := by
  have pow : OrderTwo q ((2^q:ℕ):ℤ) := by simpa using OrderTwo.pow q
  have h := unique_borrow high pow (by omega) (by
    exact Nat.pow_le_pow_right (by decide) (by omega)) lt
    (Nat.zero_le i) (by simp)
  simpa only [Nat.add_sub_cancel_left, Nat.add_zero, add_comm i N, column] using h

theorem step_order (high : OrderTwo (q+t) N) (lo : i+1 < 2^q)
    (stamp : OrderTwo s ((i+1:ℕ):ℤ)) :
    OrderTwo (q+t-s) (column N q (i+1)-column N q i) := by
  have enough : s < q := by
    have dv : 2^s ∣ i+1 := by exact_mod_cast stamp.lower
    have bound := Nat.le_of_dvd (by omega : 0 < i+1) dv
    by_contra! ge
    have := Nat.pow_le_pow_right (by decide : 0<2) ge
    omega
  have step : OrderTwo s (((N+i+1-2^q:ℕ):ℤ)) := by
    have dv : 2^q ∣ N := by
      have h : 2^(q+t) ∣ N := by exact_mod_cast high.lower
      exact dvd_trans (Nat.pow_dvd_pow _ (by omega)) h
    have base := Nat.le_of_dvd (show 0 < N by have := high.ne_zero;omega) dv
    have before : (2:ℤ)^(s+1) ∣ ((N-2^q:ℕ):ℤ) := by
      exact_mod_cast dvd_trans (Nat.pow_dvd_pow _ (show s+1 ≤ q by omega))
        (Nat.dvd_sub dv (dvd_refl _))
    rw [show N+i+1-2^q=i+1+(N-2^q) by omega,Nat.cast_add]
    exact stamp.add before
  have diff : ((N+i+1-2^q:ℕ):ℤ)*(column N q (i+1)-column N q i) =
      (2:ℤ)^q * column N q i := by
    have eq := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (N+i) (2^q))
    have bound : 2^q ≤ N+i+1 := by
      have dv : 2^(q+t) ∣ N := by exact_mod_cast high.lower
      have low := Nat.le_of_dvd (show 0 < N by have := high.ne_zero;omega) dv
      have := Nat.pow_le_pow_right (by decide : 0<2) (show q ≤ q+t by omega)
      omega
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub bound,Nat.cast_pow,Nat.cast_ofNat] at eq
    rw [Nat.cast_sub bound,Nat.cast_pow,Nat.cast_ofNat]
    unfold column
    rw [← Nat.add_assoc N i 1]
    linear_combination -eq
  apply step.cancel
  rw [diff,show s+(q+t-s)=q+t by omega]
  exact (OrderTwo.pow q).mul (column_order high (by omega))

/-- Over an interval of consecutive integers the largest order
    occurs only once. This is the only place a leading bit can change. -/
theorem single_peak (lo : a < b) (hi : b < 2^q) :
    ∃ s i, s < q ∧ a < i ∧ i ≤ b ∧ OrderTwo s (i:ℤ) ∧
      ∀ j, a < j → j ≤ b → 2^s ∣ j → j=i := by
  classical
  let P := fun r : ℕ => ∃ i, a < i ∧ i ≤ b ∧ 2^r ∣ i
  let m := Nat.findGreatest P q
  have first : P 0 := ⟨b,lo,le_rfl,by simp⟩
  obtain ⟨i,li,ub,dv⟩ := Nat.findGreatest_spec (Nat.zero_le q) first
  change 2^m ∣ i at dv
  have less : m < q := by
    have low := Nat.le_of_dvd (by omega : 0 < i) dv
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have none : ¬ P (m+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self m) less
  have sep (x y : ℕ) (start : a<x) (endAt : y ≤ b) (lt : x<y)
      (dx : 2^m ∣ x) (dy : 2^m ∣ y) : False := by
    have width := Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub dy dx)
    obtain ⟨z,eq⟩ := dx
    have odd : ¬2 ∣ z := by
      rintro ⟨n,h⟩
      apply none
      exact ⟨x,start,by omega,n,by rw [eq,h,pow_succ,mul_assoc]⟩
    obtain ⟨n,h⟩ : 2 ∣ z+1 := by omega
    apply none
    refine ⟨x+2^m,by omega,by omega,n,?_⟩
    rw [eq,← Nat.mul_succ,Nat.succ_eq_add_one,h,pow_succ,mul_assoc]
  refine ⟨m,i,less,li,ub,⟨by exact_mod_cast dv,?_⟩,?_⟩
  · intro bad
    exact none ⟨i,li,ub,by exact_mod_cast bad⟩
  · intro j lj uj dj
    exact le_antisymm (le_of_not_gt (fun h => sep i j li uj h dv dj))
      (le_of_not_gt (fun h => sep j i lj ub h dj dv))

theorem interval_divides (high : OrderTwo (q+t) N) (hi : b < 2^q) (le : a ≤ b)
    (other : ∀ j, a < j → j ≤ b → ¬ 2^s ∣ j) :
    (2:ℤ)^(q+t-s+1) ∣ column N q b-column N q a := by
  induction b,le using Nat.le_induction with
  | base => simp
  | succ i ge ih =>
    have old := ih (by omega) (fun j lj uj => other j lj (by omega))
    obtain ⟨w,ord⟩ := OrderTwo.exists_of_ne (show ((i+1:ℕ):ℤ) ≠ 0 by omega)
    have lt : w < s := by
      by_contra! bad
      exact other (i+1) (by omega) le_rfl (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) bad) ord.lower)
    have ord' := step_order high hi ord
    have small : w < q := by
      have : 2^w ∣ i+1 := by exact_mod_cast ord.lower
      have lb := Nat.le_of_dvd (by omega : 0 < i+1) this
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      omega
    have dv := dvd_trans (pow_dvd_pow (2:ℤ)
      (show q+t-s+1 ≤ q+t-w by omega)) ord'.lower
    convert dvd_add dv old using 1
    ring

theorem common_prefix (high : OrderTwo (q+t) N) (le : a ≤ b) (hi : b < 2^q)
    (close : (2:ℤ)^(q+t-u+1) ∣ column N q b-column N q a) :
    b/2^u=a/2^u := by
  by_contra ne
  have diff := Nat.div_le_div_right le (c:=2^u)
  have mid := Nat.div_mul_le_self b (2^u)
  have left : a < b/2^u*2^u :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (by omega)
  obtain ⟨s,i,lt,small,large,ord,unique⟩ := single_peak (by omega : a < b) hi
  have peak : u ≤ s := by
    by_contra! low
    have dv : 2^u ∣ b/2^u*2^u := dvd_mul_left _ _
    have eq := unique _ left mid (dvd_trans (Nat.pow_dvd_pow _ low.le) dv)
    rw [eq] at dv
    exact ord.upper (by exact_mod_cast dvd_trans (Nat.pow_dvd_pow _ low) dv)
  cases i with
  | zero => omega
  | succ j =>
    have l := interval_divides high (by omega : j < 2^q) (by omega : a ≤ j)
      (s:=s) fun h lo hi bad => by have := unique h lo (by omega) bad;omega
    have r := interval_divides high hi large
      (s:=s) fun h lo hi bad => by have := unique h (by omega) hi bad;omega
    have sub := dvd_sub (dvd_sub (dvd_trans (pow_dvd_pow (2:ℤ)
      (show q+t-s+1 ≤ q+t-u+1 by omega)) close) r) l
    apply (step_order high (by omega : j+1 < 2^q) ord).upper
    convert sub using 1
    ring

end Stripes.Three

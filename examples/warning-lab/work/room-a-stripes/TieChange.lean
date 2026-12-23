import TwinDifference

namespace Stripes.Stride

variable {m h N M i j b r : ℕ} {F G : ℕ → ℤ} {x y P Q : ℤ}

structure Tie (m b j r : ℕ) : Prop where
  small : max b j < 2^m
  hit : Crosses (min b j) (max b j) r
  pos : 0 < min b j
  same : 2*(m-(min b j).log2)=m-r

theorem Tie.lt (t : Tie m b j r) : r < m := by
  obtain ⟨z,lo,hi,ord,_⟩ := unique_peak t.hit
  have pay : 2^r ≤ z := input_ge ord
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((pay.trans hi).trans_lt t.small)

theorem split_change (left : Law m 1 x F) (right : Law m 1 y G)
    (step : OrderTwo h (x-y)) (deep : m ≤ h) (low : r < m)
    (peak : Crosses i j r) (top : j < 2^m) (unit : OrderTwo 0 P)
    (safe : (2:ℤ)^(h-m+1) ∣ P-Q) :
    OrderTwo (h-r) ((F j-F i)*P-(G j-G i)*Q) := by
  have precise := (left.block right step (by simpa) peak top).mul unit
  rw [one_mul,Nat.add_zero] at precise
  have part := (right.interval peak top).lower
  rw [one_mul] at part
  have late := mul_dvd_mul part safe
  rw [← pow_add] at late
  convert precise.add (dvd_trans (pow_dvd_pow _ (by omega)) late) using 1
  ring

theorem paired_change (t : Tie m b j r) (left : OrderTwo m (N:ℤ))
    (right : OrderTwo m (M:ℤ)) (step : OrderTwo h ((N:ℤ)-M)) :
    (2:ℤ)^(h-r+1) ∣ twin N (min b j)-twin M (min b j) := by
  have difference : m ≤ h := step.le (dvd_sub left.lower right.lower)
  have ne : (N:ℤ)+M ≠ 0 := by
    have := left.ne_zero
    omega
  obtain ⟨s,price⟩ := OrderTwo.exists_of_ne ne
  have high := price.le (equal_add left right)
  have gain : OrderTwo (h+s) (-((N:ℤ)^2)- -((M:ℤ)^2)) := by
    convert (step.mul price).neg using 1
    ring
  have pos := t.pos
  have bound := (min_le_max (a:=b) (b:=j)).trans_lt t.small
  have power := (Nat.log2_lt pos.ne').mpr bound
  have atEnd := (twin_law left).at_end (twin_law right) gain (by omega) pos bound
  have := t.same
  have := t.lt
  exact dvd_trans (pow_dvd_pow _ (by omega)) atEnd.lower

theorem tail_change (t : Tie m b j r) (left : OrderTwo m (N:ℤ))
    (right : OrderTwo m (M:ℤ)) (step : OrderTwo h ((N:ℤ)-M)) :
    OrderTwo (h-r) ((plus N b*minus N j-twin N (min b j))-
      (plus M b*minus M j-twin M (min b j))) := by
  have deep := step.le (dvd_sub left.lower right.lower)
  have l := (le_max_left b j).trans_lt t.small
  have u := (le_max_right b j).trans_lt t.small
  have neg : OrderTwo h (-(N:ℤ)- - (M:ℤ)) := by
    convert step.neg using 1
    ring
  have peak := t.hit
  rcases le_total b j with lo|lo
  · rw [min_eq_left lo,max_eq_right lo] at peak
    have keep := (plus_law left).safe_change (plus_law right) step (by simpa) l
    rw [one_mul] at keep
    have cost := split_change (minus_law left) (minus_law right) neg deep t.lt peak u
      ((plus_law left).stays l) keep
    rw [min_eq_left lo,twin,twin]
    convert cost using 1
    ring
  · rw [min_eq_right lo,max_eq_left lo] at peak
    have keep := (minus_law left).safe_change (minus_law right) neg (by simpa) u
    rw [one_mul] at keep
    have cost := split_change (plus_law left) (plus_law right) step deep t.lt peak l
      ((minus_law left).stays u) keep
    rw [min_eq_right lo,twin,twin]
    convert cost using 1
    ring

theorem Tie.change (t : Tie m b j r) (left : OrderTwo m (N:ℤ))
    (right : OrderTwo m (M:ℤ)) (step : OrderTwo h ((N:ℤ)-M)) :
    OrderTwo (h-r) (residual N b j-residual M b j) := by
  convert (tail_change t left right step).add (paired_change t left right step) using 1
  unfold residual
  ring

end Stripes.Stride

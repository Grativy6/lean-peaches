import RouteAmount

noncomputable section
namespace Stripes.Group3
open Slide Seven Center SquareTest Terms

variable {p : Route} {m t a d u n z v : ℕ}

theorem visible (late : 28 ≤ m) : 14*m+80 < 2^m := by
  induction m,late using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ];omega

theorem from_seed (late : 28 ≤ m) (ok : p.Valid)
    (fit : t ≤ 2^(m-1)) (form : t=length m*p.w+p.r*v) (pos : 0 < v)
    (old : 4 ≤ d) (seed : Frequency.Seed (2^m*t+p.b) (2^(m+p.q)*v+p.i) d) :
    (length m:ℤ)^2*2^(p.precision m) ∣ p.amount (length m) v := by
  let n := 2^m*t
  let z := 2^(m+p.q)*v
  let J := 7*m
  have shape := ok.shape
  have low := shape.first
  have hi := shape.last
  have start := shape.side
  have pay : 2^m ∣ n := dvd_mul_right _ _
  have even : Odd (n+1) := by
    have dv : 2 ∣ n := dvd_trans (by simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ m)) pay
    obtain ⟨x,eq⟩ := dv
    exact ⟨x,by rw [eq]⟩
  have width : 2^m ≤ z := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m p.q)).trans
    (Nat.le_mul_of_pos_right _ pos)
  have near : High (z:ℚ) ((m:ℤ)+p.q) := by
    simpa only [Nat.cast_add] using power_div (show 2^(m+p.q) ∣ z from dvd_mul_right _ _)
  have big := visible late
  have bound : n+p.b ≤ 2^(2*m) := by
    have sm := Nat.mul_le_mul_left (2^m) fit
    rw [← pow_add,show m+(m-1)=2*m-1 by omega] at sm
    have pow := Nat.two_pow_pos (2*m-1)
    have eq : 2^(2*m)=2^(2*m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    unfold n
    omega
  have inside : z+p.i ≤ n+p.b := (Frequency.seed_small seed).1
  have outer := (Nat.log_mono_right bound).trans (Nat.log_pow (by decide) (2*m)).le
  have log := (Nat.log_mono_right inside).trans outer
  obtain ⟨h,slack,cap,budget,room⟩ := target_room shape late
  have hit : High (shortMoment (n+p.b) (z+p.i) (J+p.i)) (p.target m) := by
    apply Slide.truncate (by unfold J;omega) inside outer (by unfold J;omega)
    have source : High (moment (z+p.i) (n+p.b) 1)
        (((z+p.i+1)/2:ℕ) - (Nat.log 2 (z+p.i):ℤ)) := Seeds.seed_precision old seed
    exact source.of_le (by omega)
  have rate := shape.rate
  have power := factor_price pay (near.of_le (by omega : (m:ℤ)+4 ≤ m+p.q))
    (by omega : 2 ≤ p.i) (shape.spare.trans late) shape.gain shape.which
    shape.factor (shape.enough.trans late)
  have entryBound := entry_high late slack cap pay even near rate
    (by unfold J;omega : 5*m ≤ J) (by unfold J;omega) (by unfold J;omega) (by unfold J;omega)
    start hit (by unfold J;omega) budget power
  exact project_amount late ok (by rw [← form] : n=2^m*(length m*p.w+p.r*v))
    (rfl : z=2^(m+p.q)*v) entryBound

/-- Strip off the odd part of 1+b*i from the offset using the address.
    This gives the same variable v in the order test and ordinary bound. -/
theorem locate (late : 28 ≤ m) (ok : p.Valid) (fit : t ≤ 2^(m-1))
    (form : t=length m*p.w+u) (pos : 0 < u)
    (address : (1+p.b*p.i)*(a-p.i)=2^(m+p.i)*u)
    (size : 2^p.i*u < (1+p.b*p.i)*t)
    (old : 4 ≤ d) (seed : Frequency.Seed (2^m*t+p.b) a d) :
    ∃ v : ℕ, 0 < v ∧ v*p.gap < p.w*length m ∧
      (length m:ℤ)^2*2^(p.precision m) ∣ p.amount (length m) v := by
  have eq := ok.shape.row
  have small := ok.shape.small
  have coprime := (Nat.coprime_two_left.mpr ok.shape.odd).symm
  have div : p.r ∣ u := by
    apply (coprime.pow_right (m+p.i)).dvd_of_dvd_mul_left
    rw [← address,eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨v,rfl⟩ := div
  have live : 0 < v := by by_contra! bad;rw [Nat.eq_zero_of_le_zero bad,mul_zero] at pos;omega
  have nz := ok.shape.nz
  have scale : 2^(m+p.i)=2^(p.i-p.q)*2^(m+p.q) := by rw [← pow_add];congr 1;omega
  rw [eq,scale,mul_assoc,mul_assoc,mul_left_comm (2^(m+p.q)) p.r] at address
  have addr := Nat.eq_of_mul_eq_mul_left nz (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) address)
  have here : a=2^(m+p.q)*v+p.i := by
    have := Nat.mul_pos (Nat.two_pow_pos (m+p.q)) live
    omega
  have place : 2^p.q*v < t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=1+p.b*p.i)
    convert size using 1
    rw [eq,show (2:ℕ)^p.i=2^(p.i-p.q)*2^p.q by rw [← pow_add,Nat.sub_add_cancel small]]
    ring
  have gap : v*p.gap < p.w*length m := by
    rw [Route.gap,Nat.mul_sub,mul_comm v,mul_comm v,mul_comm p.w]
    have := ok.shape.lo
    have := Nat.mul_pos (Nat.two_pow_pos (m-3)) (show 0 < p.w by omega)
    unfold length at *
    omega
  rw [here] at seed
  exact ⟨v,live,gap,from_seed late ok fit form live old seed⟩

end Stripes.Group3

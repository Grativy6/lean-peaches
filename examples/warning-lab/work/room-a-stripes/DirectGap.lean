import DigitBridge
import ThreeGate
import HighBits

noncomputable section
namespace Stripes.Moments
open Center Density Window.Settling

variable {A a q D m i k t : ℕ}

theorem depth_room (start : 72 ≤ D) (high : 2^D ≤ a) (last : a < 2^(D+1))
    (lo : a < 2^i) (zero : symbol k a (i+1)=0) :
    6*D < i ∧ 4 ≤ i ∧ 16 ≤ k := by
  have least := (Nat.pow_le_pow_right (by decide : 0 < 2) start).trans high
  have thin := symbol_small (by rw [pow_succ];omega : a < 2^(i+1)) zero
  have nz : a ≠ 0 := by omega
  have size := Nat.log_lt_of_lt_pow nz last
  have late : 6*D < i := by
    by_contra! small
    have bound : (i+1)*(Nat.log 2 a+1) ≤ (6*D+1)*(D+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have := Three.six_cost start
    omega
  exact ⟨late,by omega,by omega⟩

theorem gap_at (shape : a=A+2^q*t) (odd : Odd t)
    (pos : 1 ≤ m) (cut : A < 2^(m+1)) (cheap : A+3*m < 2*q) (early : m < q)
    (last : a < 2^(D+1)) (space : 8*D ≤ 2^q) :
    Gap a A q m D := by
  have tp : 0 < t := by obtain ⟨v,h⟩ := odd;omega
  have power : Exact ((2:ℚ)^q) q := by simpa using pow_cost q 1
  have unit : Exact (t:ℚ) 0 := by
    have ne : ¬2 ∣ t := by obtain ⟨v,h⟩ := odd;omega
    exact ⟨by positivity,by rw [nat_cost,Nat.factorization_eq_zero_of_not_dvd ne];rfl⟩
  refine ⟨pos,cut,cheap,early,by rw [shape];exact Nat.lt_add_of_pos_right (by positivity),
    last,space,?_⟩
  rw [shape,Nat.cast_add,add_sub_cancel_left,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simpa using power.mul unit

theorem tall_enough {q : ℕ} (large : 72 ≤ q) : 8*q ≤ 2^q := by
  induction q,large using Nat.le_induction with
  | base => decide
  | succ d ge ih => rw [pow_succ];omega

/-- No moment or reduction assumptions. If the low part is too
    short, a three with a zero left child cannot occur at all. -/
theorem no_overlong (large : 72 ≤ q) (pos : 1 ≤ m) (cut : A < 2^(m+1))
    (long : A+2*m ≤ q) (lo : A+2^q < 2^i)
    (three : symbol k (A+2^q) i=3) (left : symbol k (A+2^q) (i+1)=0) : False := by
  have low := cut.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m+1 ≤ q))
  have high : A+2^q < 2^(q+1) := by rw [pow_succ];omega
  have g := gap_at (by simp : A+2^q=A+2^q*1) (by decide) pos cut (by omega) (by omega)
    high (tall_enough large)
  obtain ⟨late,old,big⟩ := depth_room large (by omega) high lo left
  obtain ⟨_,_,T,cubic,_⟩ := witnesses old lo big three left
  exact (overlong g T cubic (by omega) le_rfl).not_ge long

/-- Direct consequence on the original polynomial. All numerical
    bounds and the two input labels are part of the statement. -/
theorem terminal_gap (width : 72 ≤ q) (large : 24 ≤ m)
    (low : 2^m ≤ A) (cut : A < 2^(m+1)) (long : A-margin A m ≤ q)
    (lo : A+2^q < 2^i) (three : symbol k (A+2^q) i=3)
    (left : symbol k (A+2^q) (i+1)=0) :
    2*i+2=2^q+2*q ∧ symbol k (A+2^q+2^i) (i+1)=2 ∧
      loss (cleared k) (A+2^q) i=2 := by
  have bound := (scalar_room large low).2.2.2
  have short := cut.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m+1 ≤ q))
  have high : A+2^q < 2^(q+1) := by rw [pow_succ];omega
  have g := gap_at (by simp : A+2^q=A+2^q*1) (by decide) (by omega : 1 ≤ m)
    cut (by omega) (by omega) high (tall_enough width)
  obtain ⟨late,old,big⟩ := depth_room width (by omega) high lo left
  obtain ⟨_,_,T,cubic,bridge⟩ := witnesses old lo big three left
  cases q with
  | zero => omega
  | succ j =>
    obtain ⟨depth,right,loss⟩ := terminal g T cubic late large low long lo three left bridge
    rw [pow_succ]
    exact ⟨by omega,right,loss⟩

/-- Several high bits may be present. Their population is counted by
    the order of the central binomial coefficient. -/
theorem odd_gap (width : 72 ≤ q) (large : 24 ≤ m)
    (low : 2^m ≤ A) (cut : A < 2^(m+1)) (long : A-margin A m ≤ q)
    (shape : a=A+2^q*t) (odd : Odd t) (weight : Odd (τ t))
    (high : 2^D ≤ a) (last : a < 2^(D+1)) (space : 8*D ≤ 2^q)
    (lo : a < 2^i) (three : symbol k a i=3) (left : symbol k a (i+1)=0) :
    Exact (Offset k a) i ∧ 2*i+τ t+1=2^q*t+2*q ∧
      symbol k (a+2^i) (i+1)=2 ∧ loss (cleared k) a i=2 := by
  have bound := (scalar_room large low).2.2.2
  have g := gap_at shape odd (by omega) cut (by omega) (by omega) last space
  have upper : q ≤ D := by
    have tp : 0 < t := by obtain ⟨v,h⟩ := odd;omega
    have le : 2^q ≤ a := by have := Nat.mul_le_mul_left (2^q) (show 1 ≤ t from tp);omega
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) (show D+1 ≤ q from bad)
    omega
  obtain ⟨late,old,big⟩ := depth_room (width.trans upper) high last lo left
  obtain ⟨_,_,T,cubic,bridge⟩ := witnesses old lo big three left
  obtain ⟨b,rfl,near⟩ := gap_center g T cubic (by omega) upper large low long
  cases q with
  | zero => omega
  | succ s => exact odd_block g shape weight T near late upper cubic lo three left bridge

end Stripes.Moments

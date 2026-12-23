import SmallerCut
import DirectGap

noncomputable section
namespace Stripes.Moments
open Center Density Window.Settling

variable {k m A a D q i t : ℕ}

/-- This version permits an independently supplied stronger bound for
    an individual small row. There are no moment or degree bridge inputs. -/
theorem row_to_gap {n : ℕ} (width : 72 ≤ q) (mpos : 1 ≤ m)
    (cut : A < 2^(m+1)) (cheap : A+3*m < 2*q)
    (price : n+2*m ≤ q) (paid : A+n+3*m ≤ 2*q)
    (center : ∀ b < A, 2^n ∣ Window.K.ways A b → A=2*b+1)
    (shape : a=A+2^q*t) (odd : Odd t) (weight : Odd (τ t))
    (high : 2^D ≤ a) (last : a < 2^(D+1)) (space : 8*D ≤ 2^q)
    (lo : a < 2^i) (three : symbol k a i=3) (left : symbol k a (i+1)=0) :
    Exact (Offset k a) i ∧ 2*i+τ t+1=2^q*t+2*q ∧
      symbol k (a+2^i) (i+1)=2 ∧ loss (cleared k) a i=2 := by
  have g := gap_at shape odd mpos cut cheap (by omega) last space
  have upper : q ≤ D := by
    have tp : 0 < t := by obtain ⟨v,h⟩ := odd;omega
    have le : 2^q ≤ a := by have := Nat.mul_le_mul_left (2^q) (show 1 ≤ t from tp);omega
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) (show D+1 ≤ q from bad)
    omega
  obtain ⟨late,old,big⟩ := depth_room (width.trans upper) high last lo left
  obtain ⟨_,_,T,cubic,bridge⟩ := witnesses old lo big three left
  obtain ⟨b,prior,near,div⟩ := smaller_row g T cubic (by omega) upper price paid
  have eq := center b prior div
  subst A
  cases q with
  | zero => omega
  | succ s => exact odd_block g shape weight T near late upper cubic lo three left bridge

theorem tilt_margin (large : 16 ≤ m) (low : 2^m ≤ A) :
    2*margin A m+8*m < A := by
  have := sixteen_room large low
  have scale := Nat.mul_le_mul_right (2*margin A m+3*m)
    (by nlinarith : 3 ≤ 4*(m+1)^2+2)
  nlinarith

/-- The weighted binomial proof removes the older m>=24 condition. -/
theorem odd_gap16 (width : 72 ≤ q) (large : 16 ≤ m)
    (low : 2^m ≤ A) (cut : A < 2^(m+1)) (long : A-margin A m ≤ q)
    (shape : a=A+2^q*t) (odd : Odd t) (weight : Odd (τ t))
    (high : 2^D ≤ a) (last : a < 2^(D+1)) (space : 8*D ≤ 2^q)
    (lo : a < 2^i) (three : symbol k a i=3) (left : symbol k a (i+1)=0) :
    Exact (Offset k a) i ∧ 2*i+τ t+1=2^q*t+2*q ∧
      symbol k (a+2^i) (i+1)=2 ∧ loss (cleared k) a i=2 := by
  have bound := tilt_margin large low
  exact row_to_gap (n:=request A m) width (by omega) cut (by omega)
    (by unfold request;omega) (by unfold request;omega)
    (fun _ below dv => center_sixteen large low cut below dv)
    shape odd weight high last space lo three left

theorem terminal_gap16 (width : 72 ≤ q) (large : 16 ≤ m)
    (low : 2^m ≤ A) (cut : A < 2^(m+1)) (long : A-margin A m ≤ q)
    (lo : A+2^q < 2^i) (three : symbol k (A+2^q) i=3)
    (left : symbol k (A+2^q) (i+1)=0) :
    2*i+2=2^q+2*q ∧ symbol k (A+2^q+2^i) (i+1)=2 ∧
      loss (cleared k) (A+2^q) i=2 := by
  have bound := tilt_margin large low
  have small := cut.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m+1 ≤ q))
  have one : τ 1=1 := by decide +kernel
  have turn := odd_gap16 width large low cut long
    (by rw [mul_one] : A+2^q=A+2^q*1) (by decide)
    (by rw [one];exact ⟨0,rfl⟩) (by omega : 2^q ≤ A+2^q)
    (by rw [pow_succ];omega) (tall_enough width) lo three left
  rw [one,mul_one] at turn
  exact ⟨by omega,turn.2.2⟩

end Stripes.Moments

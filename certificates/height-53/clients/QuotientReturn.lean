import clients.SquareReading

/-! Invert the row errors by the complementary quotient. Once past
the fitted prefix, they return the Mertens sum plus one common offset.
The offset comes from the original two adjusted observations. -/
namespace CleanPeaches.QuotientReturn
open Finset ArithmeticFunction MovingPair MertensEnvelope TwoReadings MeanTest

def width (H k : ℕ) := k/(H+1)

def raw (H k : ℕ) : ℚ :=
  ∑ i ∈ Ioc 0 (width H k), (moebius i:ℚ)*TailCancellation.err H (k/i)

def calibration (m : ℕ) := 2*adjusted m (2*m+1) - adjusted m (2*m+2)

theorem measured {m : ℕ} (p : 0 < m) : calibration m = drift (2*m) :=
  (TwoReadings.recover p).2.symm

theorem whole (H k : ℕ) (p : H < k) : raw H k = mertens k + drift H := by
  let L := width H k
  have bound : L ≤ k := Nat.div_le_self ..
  have pos : 0 < L := Nat.div_pos p (Nat.succ_pos _)
  have short : k < (L+1)*(H+1) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ k (Nat.succ_pos _)
  have rect := SquareReading.rectangle short
  rw [min_eq_left bound,min_eq_left p.le] at rect
  have main : (∑ i ∈ Ioc 0 L, (moebius i:ℚ) *
      ∑ j ∈ Ioc 0 H, (moebius j:ℚ)*↑(k / i / j)) = mertens L + mertens H - mertens k := by
    have h := congrArg (fun z : ℤ ↦ (z:ℚ)) rect
    unfold SquareReading.form walk at h
    simp only [Int.cast_sum,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
    simpa only [mertens,mul_sum,Nat.div_div_eq_div_mul,mul_assoc] using h
  have finish : (∑ i ∈ Ioc 0 L, (moebius i:ℚ) * ((k/i/(H+1):ℕ):ℚ)) = 1 := by
    have eq (i : ℕ) : k/i/(H+1) = L/i := by
      dsimp [L,width]
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm i]
    simp only [eq]
    have h := congrArg (fun z : ℤ ↦ (z:ℚ)) (SquareReading.fit pos le_rfl)
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_one] using h
  let a := ((H+1:ℕ):ℚ)*FirstPower.moebiusSlope H
  have term (i : ℕ) (_ : i ∈ Ioc 0 L) :
      (moebius i:ℚ)*TailCancellation.err H (k/i) =
        (moebius i:ℚ) - (moebius i:ℚ) *
        (∑ j ∈ Ioc 0 H, (moebius j:ℚ)*↑(k / i / j)) + a*((moebius i:ℚ)*↑(k/i/(H+1))) := by
    rw [TailCancellation.err,floor_reading,show Icc 1 H = Ioc 0 H by ext;simp;omega]
    unfold a
    ring
  rw [raw,sum_congr rfl term,sum_add_distrib,sum_sub_distrib,←mul_sum,main,finish]
  unfold drift a mertens L
  ring

def read (m k : ℕ) := raw (2*m) k - calibration m

theorem exact_read {m k : ℕ} (p : 0 < m) (late : 2*m < k) :
    read m k = (walk k:ℚ) := by
  rw [read,whole _ _ late,measured p,add_sub_cancel_right]
  simp [walk,mertens]

end CleanPeaches.QuotientReturn

import CleanPeaches.Seed
import clients.MertensEnvelope

/-!
# Two readings after the fitted prefix

Local exploration by Hearthline for Christopher Daniel Pang on 11 December 2026,
following Chris's request to start the independent RH certificate from the
original row in #11880 (ee0ce0a, StandardQuadrics.lean, lines 155–160).

The original proof uses an integral linear combination. The small core illustrates
it with 2x - y. Here that combination recovers the longer row's offset from two
adjusted readings of the midpoint already studied in clients/SparseCutoffs.lean.

At H = 4, the errors at 9, 10, 11 are -53/420, 83/105, -22/105. Subtracting
the two quotient sums from twice the error gives A = 787/210 at 9, then
B = 586/105 at 10 through 14. The two offsets are B - A and 2A - B.
See 'same_scales' for the exact return, 'raw_block' for the varying errors.
The sums being subtracted are additional arithmetic inputs. Bounding the
weighted squared error at arbitrarily large cutoffs remains open.

-/

namespace CleanPeaches.TwoReadings
open Finset PaidWindow MertensEnvelope

def laps (N k : ℕ) : ℚ := ((k / (N+1) : ℕ) : ℚ)

def mobiusPart (N k : ℕ) : ℚ :=
  ∑ j ∈ Ioc 0 (k / (N+1)), mertens (k / j)

def adjusted (H k : ℕ) : ℚ :=
  2 * (1 - (dyadic H).value k) - (mobiusPart H k + mobiusPart (2*H) k)

theorem split_error (H k : ℕ) (hk : 0 < k) :
    adjusted H k = laps H k * drift H + laps (2*H) k * drift (2*H) := by
  have part (N : ℕ) : 1 - (MovingPair.base N).value k =
      mobiusPart N k + laps N k * drift N := by
    rw [← TailCancellation.err, lap_reading N k hk, sum_add_distrib, sum_const]
    simp only [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mobiusPart, laps]
  unfold adjusted
  rw [dyadic, midpoint_reading]
  linarith only [part H, part (2*H)]

/-- At the first two addresses past the longer fit, the two offsets have
coefficients (1,1) and (2,1). -/
theorem two_readings {H : ℕ} (pos : 0 < H) :
    adjusted H (2*H+1) = drift H + drift (2*H) ∧
    adjusted H (2*H+2) = 2 * drift H + drift (2*H) := by
  have a : (2*H+1)/(H+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have b : (2*H+1)/(2*H+1) = 1 := Nat.div_self (by omega)
  have c : (2*H+2)/(H+1) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have d : (2*H+2)/(2*H+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [split_error H _ (by omega), split_error H (2*H+2) (by omega)]
  simp [laps, a, b, c, d]

/-- The return uses integer coefficients. Its second row is the signed
combination 2A - B from the small core's integer example. -/
theorem recover {H : ℕ} (pos : 0 < H) :
    drift H = adjusted H (2*H+2) - adjusted H (2*H+1) ∧
    drift (2*H) = 2 * adjusted H (2*H+1) - adjusted H (2*H+2) := by
  obtain ⟨a,b⟩ := two_readings pos
  rw [a,b]
  constructor <;> ring

/-- Every rational scale clears both observed denominators exactly when it
clears both offset denominators. This return uses the determinant -1 of the
two rows, without any division by the readings. -/
theorem same_scales {H : ℕ} (pos : 0 < H) (u : ℚ) :
    (Seed.Whole (u * adjusted H (2*H+1)) ∧ Seed.Whole (u * adjusted H (2*H+2))) ↔
    (Seed.Whole (u * drift H) ∧ Seed.Whole (u * drift (2*H))) := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨short,long⟩ := recover pos
    rw [short,long]
    refine ⟨⟨b-a, ?_⟩,⟨2*a-b, ?_⟩⟩ <;> push_cast <;> rw [ha,hb] <;> ring
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨a,b⟩ := two_readings pos
    rw [a,b]
    refine ⟨⟨x+y, ?_⟩,⟨2*x+y, ?_⟩⟩ <;> push_cast <;> rw [hx,hy] <;> ring

theorem transport {H k : ℕ} (pos : 0 < H) (hk : 0 < k) :
    adjusted H k =
      (2 * laps (2*H) k - laps H k) * adjusted H (2*H+1) +
      (laps H k - laps (2*H) k) * adjusted H (2*H+2) := by
  obtain ⟨a,b⟩ := recover pos
  rw [split_error H k hk, a, b]
  ring

/-- A whole interval of addresses only uses the second adjusted reading. -/
theorem block {H j k : ℕ} (pos : 0 < H) (lo : 2*j*(H+1) ≤ k)
    (hi : k < (2*j+1)*(H+1)) (hj : j ≤ H) (hk : 0 < k) :
    adjusted H k = (j : ℚ) * adjusted H (2*H+2) := by
  have a : k/(H+1) = 2*j := by
    exact Nat.div_eq_of_lt_le lo hi
  have b : k/(2*H+1) = j := by
    apply Nat.div_eq_of_lt_le
    · nlinarith only [lo, Nat.zero_le j]
    · nlinarith only [hi, hj]
  rw [transport pos hk]
  simp only [laps, a, b]
  push_cast
  ring

theorem first_block {H k : ℕ} (pos : 0 < H) (lo : 2*H+2 ≤ k) (hi : k ≤ 3*H+2) :
    adjusted H k = adjusted H (2*H+2) := by
  simpa using block (H:=H) (k:=k) (j:=1) pos (by omega) (by omega) (by omega) (by omega)

/-- Recover the unadjusted error across the first such block. The varying
Mertens sums still contribute to the actual bill. -/
theorem raw_block {H k : ℕ} (pos : 0 < H) (lo : 2*H+2 ≤ k) (hi : k ≤ 3*H+2) :
    2 * (1 - (dyadic H).value k) =
      2 * (1 - (dyadic H).value (2*H+2)) +
      2 * (mertens k - mertens (2*H+2)) + (mertens (k/2) - mertens (H+1)) := by
  have parts (n : ℕ) (l : 2*H+2 ≤ n) (u : n ≤ 3*H+2) :
      mobiusPart H n + mobiusPart (2*H) n = 2*mertens n + mertens (n/2) := by
    have a : n/(H+1) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have b : n/(2*H+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have pair : Ioc 0 (2 : ℕ) = {1,2} := by ext i; simp; omega
    simp [mobiusPart, a, b, pair, Nat.Ioc_succ_singleton]
    ring
  have eq := first_block pos lo hi
  unfold adjusted at eq
  rw [parts k lo hi, parts (2*H+2) le_rfl (by omega),
      show (2*H+2)/2 = H+1 by omega] at eq
  linarith only [eq]

set_option maxRecDepth 10000 in
theorem four :
    1 - (dyadic 4).value 9 = -53/420 ∧
    1 - (dyadic 4).value 10 = 83/105 ∧
    1 - (dyadic 4).value 11 = -22/105 ∧
    adjusted 4 9 = 787/210 ∧ adjusted 4 10 = 586/105 := by
  decide +kernel

end CleanPeaches.TwoReadings

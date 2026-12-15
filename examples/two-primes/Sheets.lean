import Triangle
import Strip

/-! Transfer the finite theorem to the complete column counts in the
two-prime chapter. Use the public Lean PEACHES replay environment. -/
namespace PrimeWorkshop.Triangle
open Eleven TwoPrimes
variable {p d e : ℕ} [Fact p.Prime]

theorem code_iff (hd : ¬p ∣ d) : d^2%p = e^2%p ↔ SameRaw p d e := by
  rw [raw_iff hd]
  change d^2 ≡ e^2 [MOD p] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,sq_eq_sq_iff_eq_or_eq_neg]
  unfold Match
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_zero_iff,Nat.cast_add,eq_neg_iff_add_eq_zero]

theorem euler (lo : 7 ≤ p) (hd : ¬p ∣ d) :
    square p d = orientation p d := by
  have m : (d%p)^(p/2)%p = 1 ↔ (legendreSym p d : ZMod p) = 1 := by
    have pow : ((d%p)^(p/2))%p = 1 ↔ (d%p)^(p/2) ≡ 1 [MOD p] := by
      simp only [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < p by omega)]
    rw [pow,← ZMod.natCast_eq_natCast_iff,legendreSym.eq_pow]
    push_cast
    rw [ZMod.natCast_mod]
  have dich := legendreSym.eq_one_or_neg_one p (mt (legendreSym.eq_zero_iff p _).mpr (nonzero p hd))
  unfold square orientation
  rw [decide_eq_decide,m]
  rcases dich with k|k
  · simp [k]
  · have ne : (-1 : ZMod p) ≠ 1 := by
      intro eq
      have zero : (2 : ZMod p) = 0 := by linear_combination -eq
      have := ZMod.natCast_eq_zero_iff (2:ℕ) p
      have div : p ∣ 2 := this.mp (by simpa using zero)
      have := Nat.le_of_dvd (by decide : 0<2) div
      omega
    simp [k,ne]

theorem word_iff (lo : 7 ≤ p) (hd : ¬p ∣ d) (he : ¬p ∣ e) :
    square p d = square p e ↔ SameAligned p d e := by
  rw [euler lo hd,euler lo he,aligned_iff lo hd he]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem allowed_iff : allowed d ↔ ¬7 ∣ d ∧ ¬11 ∣ d ∧ ¬19 ∣ d := by
  simp [allowed,Nat.dvd_iff_mod_eq_zero,and_assoc]

theorem held_iff (hd : allowed d) :
    raw d = raw e ↔ SameRaw 7 d e ∧ SameRaw 11 d e ∧ SameRaw 19 d e := by
  obtain ⟨a,b,c⟩ := allowed_iff.mp hd
  simp only [raw,Prod.mk.injEq,code_iff a,code_iff b,code_iff c]

theorem requested_iff (hd : allowed d) (he : allowed e) :
    answer d = answer e ↔ SameAligned 7 d e ∧ SameAligned 11 d e ∧ SameAligned 19 d e := by
  obtain ⟨a,b,c⟩ := allowed_iff.mp hd
  obtain ⟨x,y,z⟩ := allowed_iff.mp he
  simp only [answer,Prod.mk.injEq,word_iff (by decide) a x,word_iff (by decide) b y,
    word_iff (by decide) c z]

theorem selector (d : ℕ) : (raw d).2.1 = 4 ↔ count 11 d 2 = 1 := by
  change d^2%11 = 4 ↔ legendreSym 11 (rhs d 2) + 1 = 1
  rw [show d^2%11 = 4 ↔ d^2 ≡ 4 [MOD 11] by rfl, ← ZMod.natCast_eq_natCast_iff,
    add_eq_right,legendreSym.eq_zero_iff]
  unfold rhs
  push_cast
  constructor
  · intro e
    rw [e]
    norm_num
  · intro e
    apply mul_right_cancel₀ (show (2:ZMod 11) ≠ 0 by decide)
    linear_combination -e

#print axioms held_iff
#print axioms requested_iff
#print axioms selector
end PrimeWorkshop.Triangle

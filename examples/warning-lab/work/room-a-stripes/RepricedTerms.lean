import IndexRoom
import PoleLimit

noncomputable section
namespace Stripes.Expansion
open Center Slide Finset
open Moments (high_int)

variable {a b i J k m g p t q v : ℕ}

theorem den_low (small : b ≤ 1) (new : b < i) :
    High (den i b:ℚ) b := by
  rw [high_int,den]
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simp
  rw [pow_one,Nat.choose_one_right,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
  rcases Nat.even_or_odd i with even|odd
  · exact dvd_mul_of_dvd_left (by exact_mod_cast even_iff_two_dvd.mp even) _
  · apply dvd_mul_of_dvd_right
    obtain ⟨n,eq⟩ := odd
    omega

theorem cover_terms (small : b ≤ 1) (new : b < i)
    (le : i ≤ J) (limit : J < 2^g) (big : g ≤ m) (broad : 1 ≤ p)
    (below : i < 2^(p+1)) (cost : 2^v ∣ Window.K.ways i b)
    (near : (2:ℤ)^m ∣ (a:ℤ)-i)
    (deep : High ((a:ℚ)-i) ((m:ℤ)+i-v)) (live : b ≤ k) (dv : 2^m ∣ k-b) :
    High (rest a k J i-rest i b J i) ((m:ℤ)+v-p-b) := by
  rw [rest,rest,← sum_sub_distrib]
  apply High.sum
  intro j mem
  obtain ⟨q,_,left,right⟩ := off_price le limit big near mem
  have div : (2:ℤ)^q ∣ (i:ℤ)-j :=
    high_int.mp (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];exact left.high)
  have first : High (((w k j:ℚ)-w b j)/((a:ℚ)-j)) ((m:ℤ)+v-p-b) := by
    have ne := (mem_erase.mp mem).1.symm
    have := shared_cost small cost below ne div
    exact ((weight_diff live dv j).div right).of_le (by omega)
  have second : High (((w b j:ℚ)*((a:ℚ)-i))/(((i:ℚ)-j)*((a:ℚ)-j))) ((m:ℤ)+v-p-b) := by
    by_cases old : j ≤ b
    · have := double_cost small cost broad old new div
      exact (((weight old).high.mul deep).div (left.mul right)).of_le (by omega)
    · simp [w,Nat.choose_eq_zero_of_lt (by omega : b < j),High]
  convert first.sub second using 1
  have l := left.ne
  have r := right.ne
  field_simp
  ring

theorem after_unit (small : b ≤ 1) (new : b < i)
    (le : i ≤ J) (limit : J < 2^g) (big : g ≤ m) (broad : 1 ≤ p)
    (below : i < 2^(p+1)) (cost : 2^v ∣ Window.K.ways i b)
    (near : (2:ℤ)^m ∣ (a:ℤ)-i)
    (deep : High ((a:ℚ)-i) ((m:ℤ)+i-v)) (live : b ≤ k) (dv : 2^m ∣ k-b) :
    High ((den i b:ℚ)*((a:ℚ)-i)*(rest a k J i-rest i b J i)) (2*(m:ℤ)+i-p) := by
  have all := cover_terms small new le limit big broad below cost near deep live dv
  exact (((den_low small new).mul deep).mul all).of_le (by omega)

end Stripes.Expansion

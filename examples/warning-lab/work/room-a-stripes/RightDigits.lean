import ShortDigits

noncomputable section
namespace Stripes.Binary
open Slide Expansion SquareTest Seven Center
open Window.Roots (places)

variable {b i t m u w r y h a : ℕ}

theorem odd_scale (order : OrderTwo r (u:ℤ)) : ∃ z : ℕ, u=2^r*z ∧ Odd z := by
  have dvd : 2^r ∣ u := by exact_mod_cast order.lower
  obtain ⟨z,eq⟩ := dvd
  refine ⟨z,eq,?_⟩
  rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
  intro bad
  have no : 2^(r+1) ∣ u := by rw [eq,pow_succ];exact mul_dvd_mul (dvd_refl _) bad
  exact order.upper (by exact_mod_cast no)

theorem unit_digits (ok : Witness b m t i w u) (late : 28 ≤ m) (side : b ≤ 1)
    (order : OrderTwo r (u:ℤ)) (form : w=2^(2*r+debit i b i.log2)*a) :
    High (2^i.log2*shortPrice b i-2^(debit i b i.log2)*(a:ℚ))
      (↑(debit i b i.log2:ℕ)+3) := by
  obtain ⟨z,mult,odd⟩ := odd_scale order
  obtain ⟨v,_,old,_,cost⟩ := ok.read
  rw [old.unique order] at cost
  have force := ok.limit
  have wide := (covers late).2
  have price := (exact_short ok.large ok.low ok.hi side).high
  have test := ok.residue
  rw [form,mult,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    pow_add] at test
  have shift := (test.div (exact_two (2*r))).of_le
    (by omega : (↑(debit i b i.log2:ℕ)+3:ℤ) ≤ _)
  have take := price.mul (Group3.square_unit odd)
  convert shift.sub take using 1
  rw [mul_comm 2 r,pow_mul]
  field_simp
  ring

theorem leading_anchor (ok : Witness b m (right a h m y) i w u)
    (early : y < 2^(m-m.log2)) (split : h ≤ i.log2) (late : 28 ≤ m)
    (order : OrderTwo r (y:ℤ)) (reduced : Odd a) (side : b ≤ 1)
    (edge : i ≤ 2^i.log2+b) : a%8=1 := by
  have position := index_aligned ok early split late order reduced
  obtain ⟨off,link⟩ := aligned ok early split late
  have unit := unit_digits ok late side (off.symm ▸ order : OrderTwo r (u:ℤ))
    (a:=a) (by rwa [← show i.log2-h=2*r+debit i b i.log2 by omega])
  rw [debit,ite_eq_left edge,pow_one] at unit
  have cmp := (leading_digits ok.large ok.low ok.hi side edge).sub unit
  have pay : High (((2*(a:ℤ)-2):ℤ):ℚ) (↑(4:ℕ)) := by
    convert cmp using 1
    push_cast
    ring
  have div := Moments.high_int.mp pay
  omega

theorem odd_fractions (late : 28 ≤ m) (early : y < 2^(m-m.log2))
    (odd : Odd y) (start : h ≤ 2 ∨ h=3 ∧ a=3)
    (fit : right a h m y ≤ 2^(m-1)) : Full m (right a h m y) := by
  have order : OrderTwo 0 (y:ℤ) := OrderTwo.unit (by
    exact_mod_cast (show ¬2∣y by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact odd))
  have both (b : ℕ) (side : b ≤ 1) :
      (places (row b m (right a h m y))).card=row b m (right a h m y) := by
    by_contra loss
    obtain ⟨i,w,u,ok⟩ := of_loss late side fit loss
    have low := ok.large
    have hi := index_ceiling ok early late order
    rcases start with short|⟨rfl,rfl⟩
    · omega
    have edge : i ≤ 2^i.log2+b := by rw [show i.log2=4 by omega];omega
    have contra := leading_anchor ok early (by omega) late order (by decide) side edge
    omega
  exact ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

end Stripes.Binary

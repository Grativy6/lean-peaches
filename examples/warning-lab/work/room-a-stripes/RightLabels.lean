import BinaryDebit
import FixedSlopes

namespace Stripes.Binary
open Slide Expansion SquareTest Seven
open Window.Roots (places)

variable {m b i s t u a w y r h : ℕ}

/-- Resolution h means that t is y steps above a·2^(m-h).
    For now y is in the first block of size 2^(m-floor(log₂ m)). -/
def right (a h m y : ℕ) := 2^(m-h)*a+y

theorem aligned (ok : Witness b m (right a h m y) i w u)
    (early : y < 2^(m-m.log2)) (split : h ≤ i.log2) (late : 28 ≤ m) :
    u=y ∧ w=2^(i.log2-h)*a := by
  have limit := ok.limit
  have deep := (covers late).2
  have small := early.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : m-m.log2 ≤ m-i.log2))
  have form := ok.form
  rw [right,show 2^(m-h)=2^(m-i.log2)*2^(i.log2-h) by
    rw [← pow_add,show m-i.log2+(i.log2-h)=m-h by omega],mul_assoc] at form
  have off : u=y := by
    have test := congrArg (· % 2^(m-i.log2)) form
    rw [add_comm _ y,add_comm _ u,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt ok.short] at test
    exact test.symm
  rw [off] at form
  exact ⟨off,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_right_cancel form.symm)⟩

theorem index_ceiling (ok : Witness b m (right a h m y) i w u)
    (early : y < 2^(m-m.log2)) (late : 28 ≤ m) (order : OrderTwo r (y:ℤ)) :
    i.log2 ≤ h+2*r+1 ∧ i ≤ 2^(h+2*r+1)+b := by
  have price : i.log2 ≤ h+2*r+debit i b i.log2 := by
    rcases le_or_gt h i.log2 with smaller|big
    · obtain ⟨off,link⟩ := aligned ok early smaller late
      obtain ⟨d,_,pay,blk,_⟩ := ok.read
      rw [off] at pay
      rw [link,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at blk
      have dv := blk.le (dvd_mul_right ((2:ℤ)^(i.log2-h)) (a:ℤ))
      have := pay.unique order
      omega
    omega
  have high := ok.hi
  unfold debit at price
  split at price
  · have := Nat.pow_le_pow_right (by decide : 0<2) price
    omega
  have := high.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : i.log2+1 ≤ h+2*r+1))
  omega

theorem index_aligned (ok : Witness b m (right a h m y) i w u)
    (early : y < 2^(m-m.log2)) (split : h ≤ i.log2) (late : 28 ≤ m)
    (order : OrderTwo r (y:ℤ)) (reduced : Odd a) :
    i.log2=h+2*r+debit i b i.log2 := by
  obtain ⟨off,link⟩ := aligned ok early split late
  obtain ⟨d,_,pay,blk,_⟩ := ok.read
  rw [off] at pay
  rw [link,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at blk
  have unit : ¬(2:ℤ) ∣ (a:ℤ) := by exact_mod_cast (show ¬2∣a by
    rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact reduced)
  have marker := blk.unique (OrderTwo.scaled (i.log2-h) unit)
  have := pay.unique order
  omega

theorem right_eventually (h R : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ a y, y < 2^(m-m.log2) → ¬2^(R+1) ∣ y →
      right a h m y ≤ 2^(m-1) → Full m (right a h m y) := by
  obtain ⟨T,stop⟩ := Fixed.loss_escape (max 16 (2^(h+2*R+1)+1))
  refine ⟨max T 28,?_⟩
  intro m large a y early bits fit
  have late : 28 ≤ m := by omega
  obtain ⟨r,price⟩ := OrderTwo.exists_of_ne (show (y:ℤ)≠0 by
    intro zero
    have : y=0 := by omega
    exact bits (by rw [this];simp))
  have lo : r ≤ R := by
    by_contra! bad
    exact bits (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) bad) price.lower)
  have both (b : ℕ) (small : b ≤ 1) :
      (places (row b m (right a h m y))).card=row b m (right a h m y) := by
    by_contra loss
    obtain ⟨x,i,j,u,d,high,tr,old,seed⟩ := stop m (by omega) _ fit _ small loss
    have deep : 16 ≤ i := by omega
    obtain ⟨w,ok⟩ := get fit tr deep
    have limit := (index_ceiling ok early late price).2
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h+2*r+1 ≤ h+2*R+1)
    omega
  exact ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

end Stripes.Binary

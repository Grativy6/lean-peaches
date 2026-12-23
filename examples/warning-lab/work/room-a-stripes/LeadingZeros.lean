import FromEight
import BlockDigits

/- The first group has disappeared. At sample length four, the exact
   quotient improves the relative bound to 1/8. Deeper groups cost
   at least eight leading zeros of the low part. -/
noncomputable section
namespace Stripes.Left
open Slide Expansion SquareTest Seven

variable {m s i z b u t a r : ℕ}

def zeros (m t s width : ℕ) := t % 2^(m-s) < 2^(m-s-width)

structure Clue (m t r s : ℕ) : Prop where
  window : WindowAt m 2 t s
  large : 3 ≤ s
  price : 2+2*r ≤ s
  digits : 2^(2*r) ∣ t/2^(m-s)
  three : zeros m t s 3
  eight : 4 ≤ s → zeros m t s 8

theorem regular_margin (late : 28 ≤ m) (start : 4 ≤ s) (under : s ≤ m.log2) :
    margin m s ≤ 2^(m-s-8) := by
  have step (p : ℕ) (low : 4 ≤ p) : 2*p+8 ≤ 2^p := by
    induction p,low using Nat.le_induction with
    | base => decide
    | succ p _ ih => rw [pow_succ];omega
  have room := step s start
  have cap := (Nat.pow_le_pow_right (by decide : 0 < 2) under).trans
    (Nat.log2_self_le (by omega))
  exact Nat.pow_le_pow_right (by decide) (by omega : m+s-2^s ≤ m-s-8)

theorem first_margin (tr : Trace m 2 b t a i z u) (start : 8 ≤ i)
    (fit : t ≤ extent m 2) (first : i.log2 = 3) : zeros m t i.log2 3 := by
  obtain ⟨w,_,form,_,info⟩ := tr.sample (by omega) fit
  have bound := tr.size.trans_le (Nat.mul_le_mul_right t (size_zero_one tr.small))
  have small : 256*u < 9*t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    calc
      _ = 256*(2^i*u) := by ring
      _ < 256*((i+1)*t) := Nat.mul_lt_mul_of_pos_left bound (by decide)
      _ = (i+1)*2^8*t := by ring
      _ ≤ (8+1)*2^i*t := Nat.mul_le_mul_right t (ratio start)
      _ = _ := by ring
  have top := info.maxBlock
  rw [first] at form top
  have last := Nat.mul_le_mul_left (2^(m-3)) (by omega : w ≤ 3)
  have late := tr.late
  have step : 2^(m-3)=2^(m-3-3)*8 := by
    rw [show (8:ℕ)=2^3 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have low : u < 2^(m-3-3) := by omega
  rw [zeros,first,form,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  exact low

theorem trace_clue (tr : Trace m 2 b t a i z u) (start : 8 ≤ i)
    (fit : t ≤ extent m 2) (bits : 2^r ∣ t) : Clue m t r i.log2 := by
  have base : 2^2 ≤ i := by omega
  have large := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^3 ≤ i)
  have win := tr.window base fit
  obtain ⟨price,digits⟩ := tr.block_digits base fit bits
  have deep (ge : 4 ≤ i.log2) : zeros m t i.log2 8 :=
    win.edge.trans_le (regular_margin tr.late ge win.limit)
  refine ⟨win,large,price,digits,?_,deep⟩
  rcases large.eq_or_lt with eq|lt
  · exact first_margin tr start fit eq.symm
  exact (deep lt).trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : m-i.log2-8 ≤ m-i.log2-3))

theorem lost_clue (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (bits : 2^r ∣ t) (loss : ¬Full m t) : ∃ s, Clue m t r s := by
  by_contra no
  have lim : t ≤ extent m 2 := by rwa [half_range late]
  have both (b : ℕ) (small : b ≤ 1) :
      (Window.Roots.places (row b m t)).card = row b m t := by
    by_contra failed
    obtain ⟨a,i,z,u,d,tr,base,_⟩ := loss_above late small fit failed
    exact no ⟨_,trace_clue tr base lim bits⟩
  exact loss ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

theorem three_or_eight (late : 28 ≤ m) (fit : t ≤ 2^(m-1)) (loss : ¬Full m t) :
    (Odd t ∧ zeros m t 3 3) ∨ ∃ s, 4 ≤ s ∧ s ≤ m.log2 ∧ zeros m t s 8 := by
  rcases Nat.even_or_odd t with even|odd
  · obtain ⟨s,h⟩ := lost_clue late fit (by simpa [even_iff_two_dvd] using even : 2^1 ∣ t) loss
    exact Or.inr ⟨s,h.price,h.window.limit,h.eight h.price⟩
  obtain ⟨s,h⟩ := lost_clue late fit (by simp : 2^0 ∣ t) loss
  rcases h.large.eq_or_lt with eq|lt
  · exact Or.inl ⟨odd,eq.symm ▸ h.three⟩
  exact Or.inr ⟨s,lt,h.window.limit,h.eight lt⟩

end Stripes.Left

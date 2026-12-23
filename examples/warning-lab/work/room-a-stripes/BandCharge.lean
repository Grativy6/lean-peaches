import FalsePass
import BandSigns

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Seven Expansion

variable {m i b w u y s j a : ℕ}

/-- The last factor of the common denominator needs only two copies
    of the index length. This keeps the height linear in 3i. -/
theorem short_denominator (big : 64 ≤ i) (b : ℕ) :
    ∃ d, 0 < d ∧ d ≤ 2^(2*i+2*i.log2) ∧ Whole ((d:ℕ)*shortPrice b i) := by
  obtain ⟨d,base,cost⟩ := common_bound i
  refine ⟨_,Nat.mul_pos base.1 (by positivity),?_,paid_price base b⟩
  have last : i+1 ≤ 2^(i.log2+1) := Nat.lt_log2_self
  have fee := Nat.pow_le_pow_left last 2
  apply (Nat.mul_le_mul cost fee).trans
  rw [← pow_mul,← pow_add,show 2*i-2+(i.log2+1)*2=2*i+2*i.log2 by omega]

theorem narrow_height (ok : Witness b m (right 1 3 m y) i w u)
    (big : 64 ≤ i) (side : b ≤ 1) (test : Reads m y) :
    m ≤ 3*i+4*i.log2+17 := by
  obtain ⟨d,dp,dc,⟨z,dz⟩⟩ := short_denominator big b
  obtain ⟨pos,top⟩ := comparison_size ok big
  have clear : Whole ((↑(d*45045:ℕ):ℚ)*(first*w-2*C b i)) := by
    refine ⟨-(d:ℤ)*32737017382*w-2*45045*2^i.log2*z,?_⟩
    push_cast
    rw [← dz,first_value,C]
    ring
  have low := height_lower pos (compare_square ok side test)
    (Nat.mul_pos dp (by decide)) clear
  have cap : (↑(d*45045:ℕ):ℚ) ≤ 2^(2*i+2*i.log2+16) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul dc (by decide : 45045 ≤ 2^16)
  have limit := low.trans (mul_le_mul cap top pos.le (by positivity))
  rw [← pow_add,pow_le_pow_iff_right₀ (by decide : (1:ℚ)<2)] at limit
  omega

theorem charge_six (n : ℕ) (large : 6 ≤ n) : 58+n ≤ 2^n := by
  induction n,large using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem charge_offset (tr : Trace m 2 b (right 1 3 m y) a i j u)
    (ok : Witness b m (right 1 3 m y) i w u)
    (ok6 : 6 ≤ i.log2) (mir : Mirror m y) : u < 2^bandLo m := by
  have fit := mirror_fit tr.late mir.top
  have cap := ok.limit
  have room := (covers tr.late).2
  have size := (tr.size.trans_le (Nat.mul_le_mul
    ((size_zero_one tr.small).trans ok.hi) fit))
  rw [← pow_add,show i.log2+1+(m-1)=m+i.log2 by omega] at size
  have small : 2^i ≤ 2^i*u := Nat.le_mul_of_pos_right _ tr.nu
  have possible := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (small.trans_lt size)
  have budget := (charge_six i.log2 ok6).trans ok.low
  have bound := narrow_height ok (by omega) tr.small mir.test
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  rw [← pow_add]
  exact size.trans_le (Nat.pow_le_pow_right (by decide) (by unfold bandLo;omega))

theorem at_least_six (tr : Trace m 2 b (right 1 3 m y) a i j u)
    (ok : Witness b m (right 1 3 m y) i w u)
    (mir : Mirror m y) : 6 ≤ i.log2 := by
  by_contra! early
  have fit := mirror_fit tr.late mir.top
  have edge := sample_margin tr.late tr.small ok.low ok.hi ok.limit fit tr.size
  have le := ok.large
  have cost := Nat.pow_le_pow_right (by decide : 0<2) le
  have eq : u=y := by
    have form := ok.form
    rw [right,mul_one] at form
    have part : 2^(m-i.log2) ∣ 2^(m-3) := pow_dvd_pow 2 (by omega)
    have size := mir.top.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : m-5 ≤ m-i.log2))
    have mody := congrArg (· % 2^(m-i.log2)) form
    rw [add_comm _ y,add_comm _ u,Nat.add_mul_mod_self_left,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd part,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt size,
      Nat.mod_eq_of_lt ok.short] at mody
    exact mody.symm
  rw [eq,SquareTest.margin] at edge
  exact mir.floor.not_gt (edge.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

end Stripes.Binary

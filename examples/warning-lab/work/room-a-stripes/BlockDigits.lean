import TerminalWindow

noncomputable section
namespace Stripes.SquareTest
open Center Expansion Slide
open Window.Roots (places)

variable {m q b t a i z u w r s : ℕ}

/-- Each trailing zero of the offset costs two trailing zeros in
    the block number, up to the available square precision. -/
theorem double_zero {C : ℚ} {n : ℕ} (integral : High C 0)
    (test : High (C*(u:ℚ)^2-w) (↑n)) (enough : 2*r ≤ n) (bits : 2^r ∣ u) :
    2^(2*r) ∣ w := by
  have part : High (u:ℚ) r := by
    rw [← Int.cast_natCast,Moments.high_int]
    exact_mod_cast bits
  have num : High (C*(u:ℚ)^2) (↑(2*r:ℕ)) := by
    rw [sq]
    exact (integral.mul (part.mul part)).of_le (by omega)
  have live : High ((w:ℤ):ℚ) (↑(2*r:ℕ)) := by
    simpa using num.sub (test.of_le (by omega : (↑(2*r:ℕ):ℤ) ≤ ↑n))
  exact_mod_cast Moments.high_int.mp live

theorem Trace.block_digits (v : Trace m q b t a i z u) (start : 2^q ≤ i)
    (fit : t ≤ extent m q) (bits : 2^r ∣ t) :
    q+2*r ≤ i.log2 ∧ 2^(2*r) ∣ t/2^(m-i.log2) := by
  have high := (covers v.late).2
  obtain ⟨w,_,form,test,info⟩ := v.sample start fit
  have low := v.lower.trans info.beginAt
  have le := info.limit
  have small := info.pos
  have cap := info.maxBlock
  have price := (price_parts v.small v.new (show 1 ≤ i.log2 by omega)
    Nat.lt_log2_self m.log2).2.2
  have split (j : ℕ) (room : 2*j ≤ m-i.log2) (cost : 2^j ∣ t) :
      2^(2*j) ∣ w ∧ q+2*j ≤ i.log2 := by
    have offset : 2^j ∣ u := by
      have left := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : j ≤ m-i.log2)) w
      rw [form] at cost
      exact (Nat.dvd_add_iff_right left).mpr cost
    have div := double_zero price test room offset
    have below := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_of_dvd small div).trans_lt cap)
    have := info.beginAt
    exact ⟨div,by omega⟩
  have little : r < i.log2 := by
    by_contra! large
    have := (split i.log2 (by omega) (dvd_trans (pow_dvd_pow _ large) bits)).2
    omega
  obtain ⟨div,top⟩ := split r (by omega) bits
  have tiny : u < 2^(m-i.log2) := by
    have bound : t ≤ 2^(m-1) := fit.trans (Nat.pow_le_pow_right (by decide)
      (by have := v.lower;omega : m-q+1 ≤ m-1))
    have base := Nat.log2_self_le (show i ≠ 0 by have := v.new;omega)
    have edge := sample_margin v.late v.small base Nat.lt_log2_self le bound v.size
    have := half_block v.late v.small low le base form small bound v.size edge
    omega
  refine ⟨top,?_⟩
  rw [form,add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt tiny,zero_add]
  exact div

theorem digit_test (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (fit : t ≤ extent m q) (bits : 2^r ∣ t) (loss : ¬Full m t) :
    ∃ s, WindowAt m q t s ∧ q+2*r ≤ s ∧ 2^(2*r) ∣ t/2^(m-s) := by
  by_contra no
  have both (b : ℕ) (small : b ≤ 1) : (places (row b m t)).card=row b m t := by
    by_contra failed
    obtain ⟨a,i,z,u,v,base⟩ := witness late small lo hi fit failed
    exact no ⟨_,v.window base fit,v.block_digits base fit bits⟩
  exact loss ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

theorem multiples_full (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (fit : t ≤ extent m q) (bits : 2^r ∣ t) (enough : m.log2 < q+2*r) :
    Full m t := by
  by_contra loss
  obtain ⟨s,win,le,_⟩ := digit_test late lo hi fit bits loss
  exact enough.not_ge (le.trans win.limit)

end Stripes.SquareTest

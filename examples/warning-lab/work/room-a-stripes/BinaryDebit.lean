import CorrectionOrder
import FromSixteen

noncomputable section
namespace Stripes.Binary
open Center Seven Slide SquareTest Expansion
open Moments (high_int)

variable {m b i t a j u w s r k : ℕ}

/-- Exact power in the block number. The previous lower bound was 2r. -/
theorem price_read (late : 28 ≤ m) (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (le : s ≤ m.log2) (side : b ≤ 1)
    (whole : 0 < w) (small : w < 2^(s-2+1))
    (form : t=2^(m-s)*w+u) (live : 0 < u)
    (square : High (priceAt m.log2 s b i*(u:ℚ)^2-w) (↑(m-s:ℕ))) :
    ∃ r, OrderTwo r (t:ℤ) ∧ OrderTwo r (u:ℤ) ∧
      OrderTwo (2*r+debit i b s) (w:ℤ) ∧ 2*r+debit i b s ≤ s-2 := by
  obtain ⟨r,off⟩ := OrderTwo.exists_of_ne (show (u:ℤ)≠0 by omega)
  obtain ⟨v,block⟩ := OrderTwo.exists_of_ne (show (w:ℤ)≠0 by omega)
  have high := SquareTest.short_order block
    (by simpa using small : (w:ℤ).natAbs < 2^(s-2+1))
  have wide := (covers late).2
  have given : Exact (w:ℚ) v := by simpa using Run.of_order block
  have same : Exact (priceAt m.log2 s b i*(u:ℚ)^2) v := by
    simpa using given.add (square.of_le (by omega : (v:ℤ)+1 ≤ ↑(m-s:ℕ)))
  have cost : Exact (u:ℚ) r := by simpa using Run.of_order off
  have eq := same.unique ((exact_price late large base last le side).mul cost.sq)
  have val : v=2*r+debit i b s := by omega
  subst v
  have step : OrderTwo r (t:ℤ) := by
    rw [form,add_comm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact off.add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : r+1 ≤ m-s)) _)
  exact ⟨r,step,off,block,by omega⟩

structure Witness (b m t i w u : ℕ) : Prop where
  large : 4 ≤ i.log2
  low : 2^i.log2 ≤ i
  hi : i < 2^(i.log2+1)
  limit : i.log2 ≤ m.log2
  live : 0 < w
  cap : w < 2^(i.log2-2+1)
  form : t=2^(m-i.log2)*w+u
  positive : 0 < u
  short : u < 2^(m-i.log2)
  residue : High (2^i.log2*shortPrice b i*(u:ℚ)^2-w) (↑(m-i.log2:ℕ))
  read : ∃ r, OrderTwo r (t:ℤ) ∧ OrderTwo r (u:ℤ) ∧
      OrderTwo (2*r+debit i b i.log2) (w:ℤ) ∧ 2*r+debit i b i.log2 ≤ i.log2-2

theorem get (fit : t ≤ 2^(m-1)) (tr : Trace m 2 b t a i j u)
    (big : 16 ≤ i) : ∃ w, Witness b m t i w u := by
  have lim : t ≤ extent m 2 := by rwa [half_range tr.late]
  have start : 2^2 ≤ i := by omega
  obtain ⟨w,_,form,price,info⟩ := tr.sample start lim
  have small := info.maxBlock
  have lo := Nat.log2_self_le (show i≠0 by omega)
  have high := (Nat.le_log2 (by omega : i≠0)).mpr (show 2^4 ≤ i by omega)
  have next := Nat.lt_log2_self (n:=i)
  have read := price_read tr.late high lo next info.limit tr.small info.pos small form tr.nu price
  have edge := sample_margin tr.late tr.small lo next info.limit fit tr.size
  have size := half_block tr.late tr.small (by omega) info.limit lo form info.pos fit tr.size edge
  exact ⟨w,high,lo,next,info.limit,info.pos,small,form,tr.nu,by omega,
    finite_square tr.late big next info.limit tr.small price,read⟩

theorem of_loss (late : 28 ≤ m) (side : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (Window.Roots.places (row b m t)).card ≠ row b m t) :
    ∃ i w u, Witness b m t i w u := by
  obtain ⟨a,i,j,u,d,tr,big,_⟩ := Group3.from_sixteen late side fit loss
  obtain ⟨w,ok⟩ := get fit tr big
  exact ⟨i,w,u,ok⟩

end Stripes.Binary

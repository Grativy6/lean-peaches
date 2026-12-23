import SampleCount

/- A count allows sparse losses anywhere. Here is where they can be.
   The same binary split of t works at every width. -/
noncomputable section
namespace Stripes.SquareTest
open Expansion Slide Center
open Window.Roots (places)
open Window.K (ways)

variable {m q b a i s t u w z : ℕ}

def margin (m s : ℕ) := 2^(m+s-2^s)

structure WindowAt (m q t s : ℕ) : Prop where
  start : q ≤ s
  limit : s ≤ m.log2
  above : 2^(m-s) < t
  pos : 0 < t % 2^(m-s)
  left : 2*(t % 2^(m-s)) < 2^(m-s)
  edge : t % 2^(m-s) < margin m s

theorem sample_margin (late : 28 ≤ m) (small : b ≤ 1)
    (base : 2^s ≤ i) (top : i < 2^(s+1)) (le : s ≤ m.log2)
    (fit : t ≤ 2^(m-1)) (size : 2^i*u < ways i b*t) : u < margin m s := by
  have tiny := (Nat.pow_le_pow_right (by decide : 0<2) le).trans (Nat.log2_self_le (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2^s:ℕ))
  rw [margin,← pow_add,Nat.add_sub_of_le (by omega : 2^s ≤ m+s)]
  calc
    _ ≤ 2^i*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) base)
    _ < ways i b*t := size
    _ ≤ 2^(s+1)*2^(m-1) := Nat.mul_le_mul ((size_zero_one small).trans top) fit
    _ = _ := by rw [← pow_add,show s+1+(m-1)=m+s by omega]

theorem margin_size (late : 28 ≤ m) (lo : 3 ≤ s) (le : s ≤ m.log2) :
    4*margin m s ≤ 2^(m-s) := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have hi := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (Nat.log2_self_le (by omega))
  have more := two_spare (2^s) (by omega)
  rw [Nat.log_pow (by decide)] at more
  rw [margin,show (4:ℕ)=2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem half_block (late : 28 ≤ m) (small : b ≤ 1) (lo : 2 ≤ s)
    (le : s ≤ m.log2) (base : 2^s ≤ i) (form : t=2^(m-s)*w+u) (live : 0 < w)
    (fit : t ≤ 2^(m-1)) (size : 2^i*u < ways i b*t) (edge : u < margin m s) :
    2*u < 2^(m-s) := by
  by_cases wide : 3 ≤ s
  · have := margin_size late wide le
    omega
  have eq : s=2 := by omega
  subst s
  have cap : 2^(m-1)=2^(m-2)*2 := by rw [← pow_succ,show m-2+1=m-1 by omega]
  have bound := (size.trans_le (Nat.mul_le_mul_right t (size_zero_one small)))
  have price : 16*u < 5*t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    calc
      _ = 16*(2^i*u) := by ring
      _ < 16*((i+1)*t) := Nat.mul_lt_mul_of_pos_left bound (by decide)
      _ = (i+1)*2^4*t := by ring
      _ ≤ (4+1)*2^i*t := Nat.mul_le_mul_right t (ratio base)
      _ = _ := by ring
  by_cases one : w=1
  · rw [one,mul_one] at form
    omega
  have extra := Nat.mul_le_mul_left (2^(m-2)) (show 2 ≤ w by omega)
  have := Nat.two_pow_pos (m-2)
  omega

theorem Trace.window (v : Trace m q b t a i z u) (low : 2^q ≤ i)
    (fit : t ≤ extent m q) : WindowAt m q t i.log2 := by
  obtain ⟨w,_,form,_,info⟩ := v.sample low fit
  have lo := v.lower.trans info.beginAt
  have top : t ≤ 2^(m-1) := fit.trans (Nat.pow_le_pow_right (by decide)
    (by have := v.lower;have := v.late;omega : m-q+1 ≤ m-1))
  have nz : i ≠ 0 := by have := v.new;omega
  have base := Nat.log2_self_le nz
  have edge := sample_margin v.late v.small base Nat.lt_log2_self info.limit top v.size
  have left := half_block v.late v.small lo info.limit base form info.pos top v.size edge
  have up := Nat.mul_le_mul_left (2^(m-i.log2)) (show 1 ≤ w from info.pos)
  have pos := v.nu
  have offset : t % 2^(m-i.log2)=u := by
    rw [form,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨info.beginAt,info.limit,by omega,?_,?_,?_⟩ <;> rwa [offset]

theorem must_fit (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (fit : t ≤ extent m q) (loss : ¬Full m t) : ∃ s, WindowAt m q t s := by
  by_contra no
  have both (b : ℕ) (small : b ≤ 1) : (places (row b m t)).card=row b m t := by
    by_contra failed
    obtain ⟨a,i,z,u,v,base⟩ := witness late small lo hi fit failed
    exact no ⟨_,v.window base fit⟩
  exact loss ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

end Stripes.SquareTest

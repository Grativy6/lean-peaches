import SampleBlock

noncomputable section
namespace Stripes.SquareTest
open Finset Center Slide Expansion
open Moments (high_int)
open Window.K (ways)

variable {b i s m q a t z u w y : ℕ}

/-- Measure the change of address in units of 2^(m+2^s).
    The resulting integer has a short bound independent of the
    possibly even factor ways i b. -/
theorem Trace.read_address (v : Trace m q b t a i z u)
    (low : 2 ≤ s) (base : 2^s ≤ i) (top : i < 2^(s+1))
    (le : s ≤ m.log2) (fit : t ≤ extent m q) :
    ∃ y : ℕ, 0 < y ∧ y < 2^(m-2*s-1) ∧
      (ways i b:ℚ)*2^(2^s:ℕ)/2^i*y=(u:ℚ) := by
  have late := (covers v.late).2
  have small : 2 ≤ q := v.lower
  have high : High (((a:ℤ)-i:ℤ):ℚ) (↑(m+2^s:ℕ)) := by
    simpa using (v.distance low base top).1
  have dvd := high_int.mp high
  have above := v.inside.trans_lt v.away
  rw [← Nat.cast_sub above.le] at dvd
  have part : 2^(m+2^s) ∣ a-i := by exact_mod_cast dvd
  obtain ⟨y,eq⟩ := part
  have pos : 0 < y := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,mul_zero] at eq
    omega
  have sub : a-i < 2^m*t := by
    have ins := v.top
    unfold row at ins
    have := v.new
    omega
  rw [eq,pow_add,mul_assoc] at sub
  have strict := (Nat.lt_of_mul_lt_mul_left sub).trans_le fit
  have short : y < 2^(m-2*s-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(2^s:ℕ))
    apply strict.trans_le
    rw [extent,← pow_add]
    have depth := Nat.mul_le_pow (by decide : 2 ≠ 1) s
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨y,pos,short,?_⟩
  have change : (a:ℚ)-i = (2:ℚ)^m * 2^(2^s:ℕ) * y := by
    rw [← Nat.cast_sub above.le,eq]
    push_cast
    rw [pow_add]
  have addr := v.addressQ
  rw [change] at addr
  field_simp
  apply mul_left_cancel₀ (show (2:ℚ)^m≠0 by positivity)
  linear_combination addr

def addressPrice (p s b i : ℕ) :=
  priceAt p s b i * ((ways i b:ℚ)*2^(2^s:ℕ)/2^i)^2

structure Sample (m q b i w t : ℕ) : Prop where
  limit : i.log2 ≤ m.log2
  beginAt : q ≤ i.log2
  pos : 0 < w
  maxBlock : w < 2^(i.log2-q+1)
  reading : ∃ y : ℕ, 0 < y ∧ y < 2^(m-2*i.log2-1) ∧
    High (addressPrice m.log2 i.log2 b i*(y:ℚ)^2-w) (↑(m-i.log2:ℕ)) ∧
    (t:ℚ) = 2^(m-i.log2)*(w:ℚ)+(ways i b:ℚ)*2^(2^i.log2:ℕ)/2^i*y

theorem Trace.sample (v : Trace m q b t a i z u) (start : 2^q ≤ i)
    (fit : t ≤ extent m q) :
    ∃ w : ℕ, z=2^(m.log2-i.log2)*w ∧ t=2^(m-i.log2)*w+u ∧
      High (priceAt m.log2 i.log2 b i*(u:ℚ)^2-w) (↑(m-i.log2:ℕ)) ∧ Sample m q b i w t := by
  have nz : i ≠ 0 := by have := v.new;omega
  have beginAt := (Nat.le_log2 nz).mpr start
  have le : i.log2 ≤ m.log2 :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le nz).trans_lt v.short))
  have low := v.lower.trans beginAt
  have base := Nat.log2_self_le nz
  have top := Nat.lt_log2_self (n:=i)
  obtain ⟨w,pos,link,form⟩ := v.coarsen (by omega) top le
  have high := v.local_square low base top le form
  have lim : w < 2^(i.log2-q+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(m-i.log2))
    rw [← pow_add,show m-i.log2+(i.log2-q+1)=m-q+1 by have := v.wide;omega]
    unfold extent at fit
    have := v.nu
    omega
  refine ⟨w,link,form,high,le,beginAt,pos,lim,?_⟩
  obtain ⟨y,positive,short,price⟩ := v.read_address low base top le fit
  refine ⟨y,positive,short,?_,?_⟩
  · rwa [addressPrice,mul_assoc,← mul_pow,price]
  · rw [price,form]
    push_cast
    rfl

theorem unique_sample {x : ℕ} (late : 28 ≤ m) (low : 2 ≤ q)
    (left : Sample m q b i w t) (right : Sample m q b i w x) : t=x := by
  have pos := left.pos
  have cap := left.limit
  have large := (covers late).2
  have start := left.beginAt
  obtain ⟨d,ord⟩ := OrderTwo.exists_of_ne (show (w:ℤ) ≠ 0 by omega)
  have small := short_order ord (by simpa using left.maxBlock :
    (w:ℤ).natAbs < 2^(i.log2-q+1))
  obtain ⟨y,live,short,hy,form⟩ := left.reading
  obtain ⟨y',_,tiny,hy',other⟩ := right.reading
  have size : y+y' < 2^(m-2*i.log2) := by
    rw [show m-2*i.log2=m-2*i.log2-1+1 by omega,pow_succ]
    omega
  have eq := same_target hy hy' live ord size (by omega)
  rw [eq] at form
  exact_mod_cast form.trans other.symm

end Stripes.SquareTest

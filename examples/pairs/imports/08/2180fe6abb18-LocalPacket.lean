import WordCount
import BlockDigits

/- The only imported analytic condition of the second reader.
   Clear the common denominator and hide the block and quotient.
   This input is proved here for every permitted m, q. -/
noncomputable section
namespace Handoff
open Stripes Stripes.Center Stripes.Moments Stripes.Slide Stripes.Expansion
open Stripes.SquareTest Window.Roots
variable {m q b t a i z u w n : ℕ}

abbrev Coefficient := ℕ → ℕ → ℤ × ℤ
def encoded (x : ℚ) := (x.num,(x.den : ℤ))
def prices (m : ℕ) : Coefficient := fun b i => encoded (priceAt m.log2 i.log2 b i)
def quadratic (B t u : ℕ) (v : ℤ × ℤ) :=
  v.2%2=1 ∧ ((B:ℤ)*B ∣ (B:ℤ)*v.1*u*u-v.2*((t:ℤ)-u))
def Packet (c : Coefficient) (m q b t i x u : ℕ) :=
  2^q ≤ i ∧ i<2^(m.log2+1) ∧ 0<u ∧ 0<x ∧ x<t ∧ (1+b*i)*x=2^i*u ∧
    quadratic (2^(m-i.log2)) t u (c b i)

def Supplied (m q : ℕ) :=
  ∃ c : Coefficient, ∀ b t, b≤1 → t≤extent m q →
    WordCount.complete (row b m t) ∨ ∃ i x u, Packet c m q b t i x u

lemma odd_denom (x : ℚ) (integral : High x 0) : (x.den : ℤ)%2=1 := by
  by_contra bad
  have den : 2∣x.den := by omega
  have hd : High (x.den:ℚ) 1 := by
    have v : (2:ℤ)^1 ∣ (x.den:ℤ) := by rw [pow_one];exact_mod_cast den
    exact_mod_cast (high_int.mpr v)
  have z := hd.mul integral
  rw [Rat.den_mul_eq_num,add_zero] at z
  have live : (2:ℤ)^1 ∣ x.num := high_int.mp z
  rw [pow_one] at live
  have part : 2 ∣ x.num.natAbs := (Int.natCast_dvd (m:=2) (n:=x.num)).mp live
  have g := Nat.dvd_gcd part den
  rw [x.reduced.gcd_eq_one] at g
  exact (by decide : ¬2∣(1:ℕ)) g

lemma certify (x : ℚ) (integral : High x 0)
    (eq : t=2^n*w+u) (test : High (x*(u:ℚ)^2-w) (n:ℤ)) :
    quadratic (2^n) t u (encoded x) := by
  refine ⟨odd_denom x integral,?_⟩
  have times := (nat_high x.den).mul test
  have e : High (((x.num*(u:ℤ)*u-(x.den:ℤ)*w:ℤ):ℚ)) (n:ℤ) := by
    rw [zero_add] at times
    push_cast
    rw [← Rat.den_mul_eq_num]
    convert times using 1
    ring
  have dv : (2:ℤ)^n∣x.num*u*u-(x.den:ℤ)*w := high_int.mp e
  obtain ⟨a0,ha⟩ := dv
  use a0
  rw [eq,encoded]
  push_cast
  linear_combination (2:ℤ)^n*ha

theorem actual (late : 28≤m) (lo : 2≤q) (hi : q≤m.log2) : Supplied m q := by
  refine ⟨prices m,?_⟩
  intro b t small fit
  by_cases exact : (places (row b m t)).card=row b m t
  · exact Or.inl ((WordCount.complete_iff _).mpr exact)
  right
  obtain ⟨a,i,z,u,h,start⟩ := witness late small lo hi fit exact
  obtain ⟨w,_,form,high,info⟩ := h.sample start fit
  have cut := price_parts small h.new (by have := info.beginAt;omega : 1 ≤ i.log2) Nat.lt_log2_self m.log2
  have ahead := h.inside.trans_lt h.away
  have d : 2^m ∣ a-i := by
    have dv:=h.gap
    rw [← Nat.cast_sub ahead.le] at dv
    exact_mod_cast dv
  obtain ⟨x,eq⟩ := d
  have p : 0<x := by
    by_contra! z
    rw [show x=0 by omega,mul_zero] at eq
    omega
  have lt : x<t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
    have last:=h.top
    have := h.new
    unfold row at last
    omega
  have read := h.address
  rw [eq,← mul_assoc,mul_comm _ (2^m),mul_assoc, pow_add,mul_assoc] at read
  have value := Nat.mul_left_cancel (Nat.two_pow_pos m) read
  have s : Window.K.ways i b=1+b*i := by
    rcases (by omega : b=0 ∨ b=1) with rfl|rfl
    · simp [Window.K.zero_limit]
    · simp [Window.Warning.one_count,Nat.add_comm]
  rw [s] at value
  exact ⟨i,x,u,start,h.short,h.nu,p,lt,value,certify _ cut.2.2 form high⟩

end Handoff

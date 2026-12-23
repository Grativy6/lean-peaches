import SquareTarget
import FewSquares

noncomputable section
namespace Stripes.SquareTest
open Finset Expansion Slide Center
open Window.Roots (places)

variable {a b t u m q z i v y : ℕ}

/-- Bits left for the *sum* of two proposed offsets. -/
def width (m q : ℕ) := m+2-2^q+1

structure Scope (m q : ℕ) : Prop where
  late : 28 ≤ m
  lo : 4 ≤ q
  hi : q ≤ m.log2
  size : 2*m.log2 ≤ 2^q

def Compatible (m q b i z u : ℕ) :=
  0 < u ∧ u < fringe m q ∧ High (coefficient m.log2 b i*(u:ℚ)^2-z) (↑(m-m.log2:ℕ))

theorem Trace.container (s : Scope m q) (fit : t ≤ extent m q)
    (v : Trace m q b t a i z u) (past : 2^q ≤ i) :
    z ∈ Ico 1 (blocks m q) ∧ Compatible m q b i z u := by
  have above := v.form
  have pos := v.nu
  have low := Nat.two_pow_pos (m-m.log2)
  have small : z < blocks m q := by
    rw [block_size s.hi] at fit
    by_contra! high
    have test := Nat.mul_le_mul_right (length m) high
    rw [mul_comm z] at test
    omega
  refine ⟨mem_Ico.mpr ⟨v.nz,small⟩,pos,?_,v.sharp (s.size.trans past)⟩
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) s.hi).trans
    (Nat.log2_self_le (by have := s.late;omega))
  have bounded : 2^(2^q)*u < (2^q+1)*t := by
    have first := v.size.trans_le (Nat.mul_le_mul_right _ (size_zero_one v.small))
    have step := Nat.mul_le_mul_right t (ratio past)
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    calc
      _ = 2^(2^q)*(2^i*u) := by ring
      _ < 2^(2^q)*((i+1)*t) := Nat.mul_lt_mul_of_pos_left first (Nat.two_pow_pos _)
      _ = (i+1)*2^(2^q)*t := by ring
      _ ≤ (2^q+1)*2^i*t := step
      _ = _ := by ring
  have hi : (2^q+1)*t ≤ 2^(m+2) := by
    have pair : 2^q+1 ≤ 2^(q+1) := by
      have := Nat.two_pow_pos q
      rw [pow_succ];omega
    apply (Nat.mul_le_mul pair fit).trans
    have := Nat.lt_two_pow_self (n:=q)
    rw [extent,← pow_add,show q+1+(m-q+1)=m+2 by omega]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2^q))
  rw [fringe,← pow_add,Nat.add_sub_of_le (by omega : 2^q ≤ m+2)]
  exact bounded.trans_le hi

theorem one_offset (s : Scope m q) (sample : z ∈ Ico 1 (blocks m q))
    (left : Compatible m q b i z u) (right : Compatible m q b i z v) : u=v := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp sample
  obtain ⟨d,ord⟩ := OrderTwo.exists_of_ne (show (z:ℤ) ≠ 0 by omega)
  have small := short_order ord (by simpa [blocks] using hi :
    (z:ℤ).natAbs < 2^(m.log2-q+1))
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) s.hi).trans
    (Nat.log2_self_le (by have := s.late;omega))
  have cap : u+v < 2^width m q := by
    have first := left.2.1
    have last := right.2.1
    unfold fringe at first last
    rw [width,pow_succ]
    omega
  have enough : width m q+d < m-m.log2 := by
    have := s.size
    have := s.lo
    have := s.hi
    unfold width
    omega
  exact same_target left.2.2 right.2.2 left.1 ord cap enough

end Stripes.SquareTest

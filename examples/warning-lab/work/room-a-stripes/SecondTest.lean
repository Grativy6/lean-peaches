import SquareCriterion
import SquareSeparation

noncomputable section
namespace Stripes.SquareTest
open Expansion Center Slide Finset
open Window.Roots (places)
open Window.K (ways)

variable {b a t m i u v q : ℕ}

def viable (m b i u : ℕ) :=
  Odd u ∧ u < fringe m m.log2 ∧
    High (coefficient m.log2 b i*(u:ℚ)^2-1) (precision m)

theorem first_bit (late : 28 ≤ m) : 2 ∣ length m := by
  have := (covers late).2
  exact dvd_pow_self _ (by omega : m-m.log2≠0)

theorem two_blocks (m : ℕ) : extent m m.log2=2*length m := by
  rw [extent,pow_succ',length]

theorem not_full (small : b ≤ 1) (short : (places (row b m t)).card ≠ row b m t) :
    ¬ Full m t := by
  intro ok
  apply short
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simpa [row] using ok.1
  · simpa [row,add_comm] using ok.2

/-- A failure in the second interval produces exactly the sample,
    address, odd offset and quadratic test used in the finite calculation.
    Both the local and shared moment thresholds are retained in Trace. -/
theorem second_test (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2*length m)
    (short : (places (row b m t)).card ≠ row b m t) :
    ∃ a i u, Trace m m.log2 b t a i 1 u ∧ 2^m.log2 ≤ i ∧
      t=length m+u ∧ viable m b i u := by
  have cap : t ≤ extent m m.log2 := by rwa [two_blocks]
  have big := (covers late).1
  have ge : 2 ≤ m.log2 := by omega
  obtain ⟨a,i,z,u,s,low,test⟩ := quotient_law late small ge le_rfl cap short
  have nz := s.nz
  have nu := s.nu
  have form := s.form
  have one : z=1 := by
    by_contra! diff
    have := Nat.mul_le_mul_left (length m) (show 2 ≤ z by omega)
    omega
  subst z
  rw [mul_one] at form
  rw [Nat.cast_one] at test
  have missed := not_full small short
  have odd := (second late fit missed).2.1
  have even := first_bit late
  have isOdd : Odd u := by rw [Nat.odd_iff] at odd ⊢;omega
  have need := either late ge le_rfl cap missed
  obtain ⟨d,y,nd,ny,found,size⟩ := small_tail cap need
  have done : d=1 := by
    by_contra! diff
    have := Nat.mul_le_mul_left (length m) (show 2 ≤ d by omega)
    omega
  rw [done,mul_one] at found
  exact ⟨a,i,u,s,low,form,isOdd,by omega,test⟩

theorem room_for_square (large : 5 ≤ q) : 3*q+14 ≤ 2^q := by
  induction q,large using Nat.le_induction with
  | base => decide
  | succ j le ih => rw [pow_succ];omega

theorem two_short (late : 32 ≤ m) (left : u < fringe m m.log2)
    (right : v < fringe m m.log2) : u+v < 2^(precision m-1) := by
  have big := (Nat.le_log2 (by omega : m≠0)).mpr (by omega : 2^5 ≤ m)
  have enough := room_for_square big
  have pow := Nat.log2_self_le (by omega : m≠0)
  have price : m+2-2^m.log2+1 ≤ precision m-1 := by unfold precision;omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) price
  rw [pow_succ] at le
  unfold fringe at left right
  omega

theorem viable_unique (late : 32 ≤ m)
    (first : viable m b i u) (other : viable m b i v) : u=v := by
  obtain ⟨oa,l,a⟩ := first
  obtain ⟨ob,r,both⟩ := other
  have large : 1 ≤ precision m := by
    unfold precision
    have := (covers (by omega : 28 ≤ m)).2
    omega
  exact unique_offset oa ob (two_short late l r)
    (by rwa [Nat.sub_add_cancel large]) (by rwa [Nat.sub_add_cancel large])

end Stripes.SquareTest

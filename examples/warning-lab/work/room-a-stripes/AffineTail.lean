import BorrowFormula
import SecondChange

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {M : ℕ}

/-- Truncate at the original address even on a later member.
    The intermediate rational calculation then has no poles. -/
def part (A B x : ℕ) := ∑ j ∈ range A, (w x j:ℚ)/((B:ℚ)-j)

theorem high_tail (p : Prefix A a n) (p' : Prefix y a M)
    (old : A ≤ j) (out : j ≠ y) (k : ℕ) :
    High ((w k j:ℚ)/((y:ℚ)-j)) (2*(n:ℤ)-27) := by
  by_cases under : j ≤ k
  · obtain ⟨u,_,price⟩ := natural_difference (Ne.symm out)
    apply ((weight under).div price).high.of_le
    have size := p.limits
    have late := p.old
    have big : 3*n ≤ A := by
      have large (m : ℕ) (h : 40 ≤ m) : 3*m ≤ 2^m-2^40+138 := by
        induction m,h using Nat.le_induction with
        | base => decide
        | succ i hi ih =>
          have := Nat.pow_le_pow_right (by decide : 0<2) hi
          rw [pow_succ]
          omega
      have := large n late
      omega
    by_cases center : j=a
    · subst j
      have := price.unique (p'.center (Ne.symm out))
      omega
    have := three_log j
    rcases p'.other center price <;> omega
  simp [High,w,Nat.choose_eq_zero_of_lt (by omega : k < j)]

theorem tail (p : Prefix A a n) (p' : Prefix y a M) (later : n ≤ M) (k : ℕ) :
    High (moment y k 1-part A y k) (2*(n:ℤ)-27) := by
  have size := p.limits
  have laterSize := p'.limits
  have := Nat.pow_le_pow_right (by decide : 0<2) later
  have sub : range A ⊆ (range (max k A+1)).erase y := by
    intro j h
    have := mem_range.mp h
    exact mem_erase.mpr ⟨by omega,mem_range_succ_iff.mpr (by omega)⟩
  rw [part,up_to y (le_max_left k A),← sum_sdiff_eq_sub sub]
  apply High.sum
  intro j mem
  obtain ⟨inside,out⟩ := mem_sdiff.mp mem
  rw [mem_range] at out
  exact high_tail p p' (by omega) (mem_erase.mp inside).1 k

theorem margin (p : Prefix A a n) (lt : j < A)
    (price : Exact ((A:ℚ)-j) u) :
    2*Nat.log 2 j+u ≤ j+27 ∧ Nat.log 2 j+2*u ≤ j+27 ∧ 3*u ≤ j+27 := by
  have := three_log j
  by_cases small : j=a
  · subst j
    have := p.limits
    have := price.unique (p.center lt.ne')
    have := Nat.log_lt_of_lt_pow (by omega : a≠0) (by omega : a < 2^10)
    omega
  rcases p.other small price with old|lg
  · by_cases zero : j=0
    · subst j;norm_num;omega
    have := Lift.log_bound (by omega : 0 < j)
    omega
  omega

end Stripes.BorrowTime

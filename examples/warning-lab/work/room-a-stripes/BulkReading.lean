import ThirtyTwoBits

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {B M E : ℕ}

/-- A finite input for many lengths. M is the length used for the
    single long lookup, B the number of bits recovered from it. -/
structure Reading (a B M y : ℕ) : Prop where
  base : a=138 ∨ a=394 ∨ a=650
  atLeast : 40 ≤ B
  length : B ≤ M
  cap : B ≤ 2^38
  even : y%2=0
  test : High (∑ j ∈ range (B+38), (w y j:ℚ)/((headAt a M:ℚ)-j)) ((B:ℤ)-2)

theorem Reading.complete (h : Reading a B M y) : High (moment (headAt a M) y 1) ((B:ℤ)-2) := by
  have old := h.length
  have start := h.atLeast
  have cap := h.cap
  have p : Prefix (headAt a M) a M := ⟨by omega,h.base,rfl⟩
  have enough := lower p
  have sub : range (B+38) ⊆ (range (max y (B+38)+1)).erase (headAt a M) := by
    intro j mem
    have := mem_range.mp mem
    exact mem_erase.mpr ⟨by omega,mem_range_succ_iff.mpr (by omega)⟩
  have diff : High (moment (headAt a M) y 1 -
      ∑ j ∈ range (B+38), (w y j:ℚ)/((headAt a M:ℚ)-j)) ((B:ℤ)-2) := by
    rw [up_to _ (le_max_left y (B+38)),← sum_sdiff_eq_sub sub]
    apply High.sum
    intro j mem
    obtain ⟨yes,no⟩ := mem_sdiff.mp mem
    rw [mem_range] at no
    obtain ⟨out,lt⟩ := mem_erase.mp yes
    obtain ⟨u,_,price⟩ := natural_difference out.symm
    by_cases free : y < j
    · simp [w,Nat.choose_eq_zero_of_lt free,High]
    apply ((weight (by omega : j ≤ y)).div price).high.of_le
    by_cases small : u ≤ 40
    · omega
    have ne : j ≠ a := by
      intro eq
      subst j
      have := price.unique (p.center (Ne.symm out))
      omega
    have tall := (p.other ne price).resolve_left (by omega)
    have size := (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 40 ≤ Nat.log 2 j)).trans (Nat.pow_log_le_self 2 (by omega : j≠0))
    have := Lift.log_bound (by omega : 0 < j)
    omega
  simpa using diff.add h.test

theorem Reading.lift (h : Reading a B M y) :
    ∃ z, Readable a 0 M z ∧ z%2^B=y%2^B := by
  have late := h.length
  have old := h.atLeast
  have p : Prefix (headAt a M) a M := ⟨by omega,h.base,rfl⟩
  obtain ⟨x,read⟩ := read_some h.base (by decide : 0 < 2) (by omega : 40 ≤ M)
  have info := p.info (by decide : 0 < 2)
  have low := read.rem
  have eq : x%2=y%2 := by have := h.even;omega
  have width := (p.dominant.precision eq (by omega : 1 ≤ B)).mp
    ((h.complete.sub (read.hit.of_le (by omega))).of_le (by omega))
  exact ⟨x,read,width⟩

theorem same_block (same : y%2^B=z%2^B) (room : n+q ≤ B) : block y n q=block z n q := by
  have lo := Deep.trim (by omega : n ≤ B) same
  exact (Stripes.Continue.digit_agree lo q).mp (Deep.trim room same)

def spanSize (n : ℕ) := if n < 64 then 14 else 32
def offset (a n : ℕ) := if n < 64 then shift a 0 else wideShift a

/-- Only the B digits in the input are needed. A complete match
    gives a lower bound and must never be counted as a resolved delay. -/
theorem Reading.classify (h : Reading a B M y) (p : Prefix A a n)
    (c : Choice A (start a 0) (rate a 0) x C D W) (s : Stops A x E)
    (late : onset a ≤ n) (room : n+spanSize n ≤ B) (small : q ≤ spanSize n) :
    n+q < E ↔ (block y n q+offset a n)%2^q=0 := by
  obtain ⟨z,read,rem⟩ := h.lift
  have reach := h.length
  rw [← same_block rem (by omega : n+q ≤ B),offset]
  unfold spanSize at room small
  split
  · rename_i early
    rw [ite_eq_left early] at room small
    simpa only [block,Nat.mod_add_mod] using stream_zero p (by decide) c s late (by omega) read small
  rename_i full
  rw [ite_eq_right full] at room small
  exact wide_test p (by omega) c s (by omega) read small

end Stripes.BorrowTime

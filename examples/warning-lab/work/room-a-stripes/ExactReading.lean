import WitnessHead

namespace Stripes.Left
open Expansion Finset

variable {m a b : ℕ}

def request (m : ℕ) := insert m (Icc 2 (headLength m))

theorem ask_count (late : 28 ≤ m) : (request m).card=headLength m := by
  obtain ⟨lo,_,hi⟩ := head_room late
  rw [request,card_insert_of_notMem (by simp;omega),Nat.card_Icc]
  omega

theorem request_equal (late : 28 ≤ m)
    (eq : ∀ j ∈ request m, atDigit m a j=atDigit m b j) :
    inspectBits m a=inspectBits m b := by
  have tail := eq m (mem_insert_self _ _)
  rw [atDigit,atDigit,Nat.sub_self,Nat.testBit_zero,Nat.testBit_zero] at tail
  have parity : a%2=b%2 := by
    have h : a%2=1 ↔ b%2=1 := by
      simpa only [decide_eq_true_eq] using
        (show decide (a%2=1)=true ↔ decide (b%2=1)=true by rw [tail])
    omega
  have depth := (head_room late).2.2
  rw [inspectBits,inspectBits,parity]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [prefixValue,prefixValue,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,Nat.testBit_div_two_pow]
  by_cases h : i < headLength m-1
  · have mem : headLength m-i ∈ request m :=
      mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩)
    have read := eq _ mem
    rw [atDigit,atDigit,show m-(headLength m-i)=i+(m-headLength m) by omega] at read
    rw [read]
  simp [h]

theorem determines (late : 28 ≤ m) (left : a ≤ 2^(m-1)) (right : b ≤ 2^(m-1))
    (same : ∀ j ∈ request m, atDigit m a j=atDigit m b j) :
    openCase m a ↔ openCase m b :=
  same_reading late left right (request_equal late same)

/-- Any fixed subset of the m digit positions which recovers this screen
    on the whole range must contain each position in the request. -/
theorem necessary_set (late : 28 ≤ m) (D : Finset ℕ)
    (range : D ⊆ Icc 1 m)
    (decides : ∀ a ∈ Icc 1 (2^(m-1)), ∀ b ∈ Icc 1 (2^(m-1)),
      (∀ j ∈ D, atDigit m a j=atDigit m b j) → (openCase m a ↔ openCase m b)) :
    request m ⊆ D := by
  intro j mem
  have whereAt : j=m ∨ 2 ≤ j ∧ j ≤ headLength m := by simpa [request] using mem
  obtain ⟨u,v,pos,top,next,hi,yes,no,agree⟩ := every_position late whereAt
  by_contra absent
  apply no
  apply (decides u (mem_Icc.mpr ⟨pos,top⟩) v (mem_Icc.mpr ⟨next,hi⟩) ?_).mp yes
  intro i seen
  have bound := (mem_Icc.mp (range seen)).2
  have le := (head_room late).2.2
  have ne : i ≠ j := by rintro rfl;contradiction
  exact agree _ (by omega : m-i ≠ m-j)

theorem minimum_read (late : 28 ≤ m) (D : Finset ℕ)
    (range : D ⊆ Icc 1 m)
    (decides : ∀ a ∈ Icc 1 (2^(m-1)), ∀ b ∈ Icc 1 (2^(m-1)),
      (∀ j ∈ D, atDigit m a j=atDigit m b j) → (openCase m a ↔ openCase m b)) :
    headLength m ≤ D.card := by
  rw [← ask_count late]
  exact card_le_card (necessary_set late D range decides)

end Stripes.Left

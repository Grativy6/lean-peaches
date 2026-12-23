import CarryReference
import OrdinaryClock

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {E : ℕ}

theorem early_bound (a : ℕ) :
    8+fixedBorrows a ≤ 13 ∧ 41 ≤ onset a ∧ onset a ≤ 46 := by
  unfold onset fixedBorrows
  split_ifs <;> omega

/-- A borrow in the run of high one-bits persists to its end. -/
theorem through_ones (p : Prefix A a n) (bit : r < 2) (word : agrees a n r x)
    (late : 46 ≤ i) (before : i ≤ n) : x%2^i < A%2^i := by
  have high := p.limits
  have eq (j : ℕ) (lo : 46 ≤ j) (cap : j ≤ n) : A%2^j=headAt a j := by
    have size : Prefix (headAt a j) a j := ⟨by omega,p.base,rfl⟩
    rw [p.eq,address_low _ p.old cap,max_eq_left (by omega),
      Nat.mod_eq_of_lt size.limits.2.2.2.1]
  induction i,late using Nat.le_induction with
  | base =>
    exact (sample_range p bit word before le_rfl).mpr (Or.inr (early_bound a).2.2)
  | succ j low ih =>
    have shorter := ih (by omega)
    have tail := Nat.mod_lt (x/2^j) (by decide : 0 < 2)
    have upper := Nat.mul_le_mul_left (2^j) (show x/2^j%2 ≤ 1 by omega)
    rw [mul_one] at upper
    rw [eq _ low (by omega)] at shorter
    rw [eq _ (by omega) before,head_step (by omega),pow_succ 2 j,Nat.mod_mul]
    omega

theorem delay_lower (p : Prefix A a n) (s : Stops A x E) (late : 40 < n) : n ≤ E := by
  by_contra! early
  have size := p.limits
  have one := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : E ≤ n-1)
  have two := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40 ≤ n-1)
  have more : 2^n=2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have := s.hit
  have := Nat.mod_lt x (Nat.two_pow_pos E)
  omega

theorem delay_iff (p : Prefix A a n) (bit : r < 2) (word : agrees a n r x)
    (s : Stops A x E) : n < E ↔ onset a ≤ n := by
  have mn := p.old
  have bound := early_bound a
  have eq : (n < E ↔ x%2^n < A%2^n) := by
    rw [Nat.mod_eq_of_lt p.limits.2.2.2.1,← not_le,← s.at_or_above (by omega : 19 ≤ n),not_le]
  rw [eq]
  by_cases late : 46 ≤ n
  · exact iff_of_true (through_ones p bit word late le_rfl) (by omega)
  rw [sample_range p bit word le_rfl (by omega)]
  omega

theorem all_digits (p : Prefix A a n) (bit : r < 2) (word : agrees a n r x)
    (s : Stops A x E) (i : ℕ) :
    x%2^i < A%2^i ↔ (8 ≤ i ∧ i < 8+fixedBorrows a) ∨ (onset a ≤ i ∧ i < E) := by
  have bounds := early_bound a
  have mn := s.minimum
  have md := p.old
  have size := p.limits
  by_cases old : i ≤ n
  · by_cases stop : E ≤ i
    · have hi := (s.at_or_above (by omega : 19 ≤ i)).mpr stop
      have := Nat.mod_le A (2^i)
      omega
    by_cases small : i ≤ 46
    · rw [sample_range p bit word old small];omega
    exact iff_of_true (through_ones p bit word (by omega) old) (by omega)
  have eq := s.at_or_above (by omega : 19 ≤ i)
  rw [Nat.mod_eq_of_lt (size.2.2.2.1.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
  have := delay_iff p bit word s
  omega

theorem total_borrows (p : Prefix A a n) (bit : r < 2) (word : agrees a n r x)
    (s : Stops A x E) :
    (x.choose A).factorization 2=fixedBorrows a+(E-onset a) := by
  have attr := early_bound a
  have low := s.minimum
  have sets : ((Ico 1 E).filter (fun j => x%2^j < A%2^j)) =
      (Ico 8 (8+fixedBorrows a)) ∪ (Ico (onset a) E) := by
    ext j
    rw [mem_filter,mem_union,mem_Ico,mem_Ico,mem_Ico,all_digits p bit word s]
    omega
  have dis : Disjoint (Ico 8 (8+fixedBorrows a)) (Ico (onset a) E) := by
    apply disjoint_left.mpr
    intro j h g
    have := mem_Ico.mp h
    have := mem_Ico.mp g
    omega
  rw [counted s.hit,sets,card_union_of_disjoint dis,Nat.card_Ico,Nat.card_Ico]
  omega

end Stripes.BorrowTime

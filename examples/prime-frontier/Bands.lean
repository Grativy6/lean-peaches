import Masks

/-! A word contains one Boolean value per subset of m labels.
setAt adds a particular excluded label. discard admits both possibilities. -/
namespace PrimeWorkshop.Frontier.Mask

def all (m : ℕ) := (1 <<< (1 <<< m)) - 1
def repeatLow (i : ℕ) : ℕ → ℕ
  | 0 => all i
  | r+1 => let word := repeatLow i r
           word ||| (word <<< (1 <<< (i+1+r)))
def without (m i : ℕ) := repeatLow i (m-(i+1))
def withBit (m i : ℕ) := all m ^^^ without m i

theorem oneShift (n : ℕ) : 1 <<< n = 2^n := by simp [Nat.shiftLeft_eq]

theorem all_iff (m j : ℕ) : (all m).testBit j = true ↔ j < 2^m := by
  simp only [all,oneShift,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem no_high (i j : ℕ) (lt : j < 2^i) : j.testBit i ≠ true :=
  by rw [Nat.testBit_lt_two_pow lt];decide

theorem repeat_iff (i r j : ℕ) :
    (repeatLow i r).testBit j = true ↔ j < 2^(i+1+r) ∧ j.testBit i ≠ true := by
  induction r generalizing j with
  | zero =>
    rw [repeatLow,all_iff,add_zero,pow_succ]
    constructor
    · exact fun h => ⟨by omega,no_high _ _ h⟩
    rintro ⟨low,h⟩
    by_contra! le
    have sub : j-2^i < 2^i := by omega
    have e := Nat.testBit_two_pow_add_eq (j-2^i) i
    rw [Nat.add_sub_of_le le,Nat.testBit_lt_two_pow sub] at e
    exact h e
  | succ r ih =>
    simp only [repeatLow,Nat.testBit_or,Bool.or_eq_true,oneShift,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,ih]
    rw [←Nat.add_assoc,pow_succ _ (i+1+r)]
    by_cases big : 2^(i+1+r) ≤ j
    · have e := Nat.testBit_two_pow_add_gt (by omega : i < i+1+r) (j-2^(i+1+r))
      rw [Nat.add_sub_of_le big] at e
      have hl : j-2^(i+1+r) < 2^(i+1+r) ↔ j < 2^(i+1+r)*2 := by omega
      simp only [←e,hl,not_lt_of_ge big,false_and,false_or,and_iff_right big]
    simp [show ¬ j ≥ 2^(i+1+r) from big,show j < 2^(i+1+r) by omega,
          show j < 2^(i+1+r)*2 by omega]

variable {m i : ℕ} {s : Bag}

theorem off (hi : i < m) (hs : s ⊆ Finset.range m) :
    holds (without m i) s ↔ i ∉ s := by
  rw [holds,without,repeat_iff,Nat.add_sub_of_le (show i+1 ≤ m from hi),
    and_iff_right (bound hs),ne_eq,bit]

theorem on (hi : i < m) (hs : s ⊆ Finset.range m) :
    holds (withBit m i) s ↔ i ∈ s := by
  have no := off hi hs
  unfold holds at *
  rw [withBit,Nat.testBit_xor,(all_iff ..).mpr (bound hs)]
  cases e : (without m i).testBit (encode s) <;> simp_all

theorem sum_insert {i : ℕ} (hi : i ∉ s) : encode (insert i s) = 2^i + encode s :=
  Finset.sum_insert hi

theorem sum_erase (mem : i ∈ s) : encode s = 2^i + encode (s.erase i) :=
  (Finset.add_sum_erase s (fun j => 2^j) mem).symm

def setAt (m i data : ℕ) :=
  withBit m i &&& (data ||| data <<< (1 <<< i))

theorem insert_iff (hi : i < m) (hs : s ⊆ Finset.range m) (data : ℕ) :
    holds (setAt m i data) s ↔ i ∈ s ∧ (holds data s ∨ holds data (s.erase i)) := by
  have key := on hi hs
  unfold holds at *
  rw [setAt,Nat.testBit_and,Bool.and_eq_true,key]
  refine and_congr_right fun h => ?_
  rw [Nat.testBit_or,Bool.or_eq_true,oneShift,Nat.testBit_shiftLeft,
      sum_erase h,decide_eq_true (by omega : 2^i+encode (s.erase i) ≥ 2^i),
      Bool.true_and,Nat.add_sub_cancel_left]

def discard (m i data : ℕ) :=
  data ||| (without m i &&& (data >>> (1 <<< i)))

theorem discard_iff (hi : i < m) (hs : s ⊆ Finset.range m) (data : ℕ) :
    holds (discard m i data) s ↔ holds data s ∨ (i ∉ s ∧ holds data (insert i s)) := by
  have key := off hi hs
  unfold holds at *
  rw [discard,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,key]
  exact or_congr_right (and_congr_right fun h => by
    rw [oneShift,Nat.testBit_shiftRight,sum_insert h])

end PrimeWorkshop.Frontier.Mask

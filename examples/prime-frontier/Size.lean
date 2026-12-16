import Closure

/-! Check a price with two tests. The proposed prefix works.
Every smaller choice of positions fails. -/
namespace PrimeWorkshop.Frontier.Mask

def lighter : ℕ → ℕ → ℕ
  | 0, b => if b == 0 then 0 else 1
  | m+1, b =>
    if b == 0 then 0 else if m < b-1 then all (m+1) else
    (lighter m b &&& all m) ||| (lighter m (b-1) <<< (1 <<< m))

variable {m b data : ℕ} {s : Bag}

theorem lighter_iff (b : ℕ) (hs : s ⊆ Finset.range m) :
    holds (lighter m b) s ↔ s.card < b := by
  induction m generalizing b s with
  | zero =>
    have : s = ∅ := by simpa using hs
    subst s
    cases b <;> simp [lighter,holds,encode]
  | succ m ih =>
    rw [lighter]
    split
    · rename_i e
      rw [beq_iff_eq] at e
      simp [e,holds]
    rename_i e
    rw [beq_iff_eq] at e
    split
    · have le := Finset.card_le_card hs
      rw [Finset.card_range] at le
      rw [holds,all_iff]
      exact iff_of_true (bound hs) (by omega)
    rw [or_iff,holds,Nat.testBit_and,Bool.and_eq_true,all_iff,holds,
        oneShift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    by_cases high : m ∈ s
    · have low : s.erase m ⊆ Finset.range m := by
        intro i hi
        obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
        have := Finset.mem_range.mp (hs h)
        exact Finset.mem_range.mpr (by omega)
      have eq := sum_erase high
      simp only [eq,not_lt_of_ge (by omega : 2^m ≤ 2^m + encode (s.erase m)),and_false,
        false_or,Nat.add_sub_cancel_left]
      rw [and_iff_right (by omega : 2^m+encode (s.erase m) ≥ 2^m)]
      change holds _ (s.erase m) ↔ _
      rw [ih (b-1) low]
      have := Finset.card_erase_add_one high
      omega
    have low : s ⊆ Finset.range m := by
      intro i hi
      have ne : i ≠ m := fun e => high (e ▸ hi)
      have := Finset.mem_range.mp (hs hi)
      exact Finset.mem_range.mpr (by omega)
    rw [and_iff_left (bound low)]
    simp only [not_le_of_gt (bound low),false_and,or_false]
    exact ih _ low

def priced (m data b : ℕ) : Bool :=
  let failures := bad m data
  let smaller := lighter m b
  decide (b ≤ m) && !failures.testBit ((1 <<< b)-1) &&
    ((smaller &&& failures) == smaller)

theorem price_sound (ok : priced m data b = true) :
    b ≤ m ∧ ¬ holds (bad m data) (Finset.range b) ∧
      ∀ s ⊆ Finset.range m, ¬ holds (bad m data) s → b ≤ s.card := by
  simp only [priced,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,oneShift,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨le,works⟩,allFail⟩ := ok
  refine ⟨le,by simp [holds,interval,works],?_⟩
  intro s hs good
  by_contra! lt
  have hit := (lighter_iff b hs).mpr lt
  have check := congrArg (fun r => Nat.testBit r (encode s)) allFail
  unfold holds at hit
  simp only [Nat.testBit_and,hit,Bool.true_and] at check
  exact good check

end PrimeWorkshop.Frontier.Mask

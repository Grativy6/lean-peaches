import Separate

/-! Complete classification for one histogram used across all lengths. -/
namespace Seven
open BinarySlices.Ticket CleanPeaches.CorpusReceipt

def factor (i : Model) : ℕ := if i = 0 then 4 else if i = 1 then 1 else 2

theorem even_gap (m : ℕ) (i : Model) :
    factor i * m = left m i ∨ factor i * m = right m i := by
  fin_cases i <;> norm_num [factor,right,left]

theorem match_gap {m : ℕ} (hm : 2 ≤ m) {i j : Model} {q : ℕ}
    (same : counts q m i = counts q m j) :
    factor i*m ≡ factor j*m [MOD q] ∨
      factor i*m + factor j*m ≡ 4*m+1 [MOD q] := by
  have sum := (bounds hm j).2.2.2.2
  rcases (counts_iff hm i j q).mp same with h|h
  · have other := aligned hm i j q h
    rcases even_gap m i with a|a <;> rcases even_gap m j with b|b <;> rw [a,b]
    · exact Or.inl h
    · rw [← sum]; exact Or.inr (Nat.ModEq.add_right _ h)
    · rw [← sum,add_comm (left m j)]; exact Or.inr (other.add_right _)
    · exact Or.inl other
  have other := crossed hm i j q h
  rcases even_gap m i with a|a <;> rcases even_gap m j with b|b <;> rw [a,b]
  · rw [← sum,add_comm (left m j)]; exact Or.inr (Nat.ModEq.add_right _ h)
  · exact Or.inl h
  · exact Or.inl other
  · rw [← sum]; exact Or.inr (other.add_right _)

theorem sufficient {q u k : ℕ} (even : 2 ∣ q) (part : u ∣ q) (odd : Odd u)
    (big : 5 ≤ u) (hk : 1 ≤ k) : Function.Injective (counts q (2^k)) := by
  intro i j same
  rcases match_gap (lower hk) same with a|a
  · have cop := (Nat.coprime_two_left.mpr odd).symm.pow_right k
    have e := Nat.ModEq.cancel_left_of_coprime cop
      (show 2^k * factor i ≡ 2^k * factor j [MOD u] by
        rw [mul_comm _ (factor i),mul_comm _ (factor j)]
        exact a.of_dvd part)
    have lt (x : Model) : factor x < u := by unfold factor; split_ifs <;> omega
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt (lt i),Nat.mod_eq_of_lt (lt j)] at e
    exact (by decide : ∀ i j, factor i = factor j → i = j) i j e
  have e := a.of_dvd even
  have zero : 2^k ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
  have no := ((zero.mul_left (factor i)).add (zero.mul_left (factor j))).symm.trans
    (e.trans ((zero.mul_left 4).add_right 1))
  simp only [mul_zero,zero_add] at no
  exact False.elim ((by decide : ¬ 0 ≡ 1 [MOD 2]) no)

theorem classify (v u : ℕ) (odd : Odd u) :
    works (2^v*u) ↔ 1 ≤ v ∧ 5 ≤ u := by
  constructor
  · intro good
    have never (k : ℕ) (hk : 1 ≤ k) (h : view k 0 = view k 1) :
        counts (2^v*u) (2^k) 0 ≠ counts (2^v*u) (2^k) 1 :=
      mt ((decodes_iff ..).mp (good k hk) 0 1 h) (by decide)
    constructor
    · by_contra! bad
      obtain ⟨k,g,_,h,_,b⟩ := separate 0 0 u odd
      apply never k g h
      simpa [show v = 0 by omega] using b
    by_contra! small
    have d : u ∣ 3 := by
      rw [Nat.odd_iff] at odd
      have : u = 1 ∨ u = 3 := by omega
      rcases this with rfl|rfl <;> decide
    let k := 6*v+4
    have hk : 1 ≤ k := by unfold k; omega
    apply never k hk (blind v 0 1)
    rw [counts_iff (lower hk)]
    right
    have r : right (2^k) 1 = 3*2^k+1 := by norm_num [right,left]; omega
    have dvd : 2^v*u ∣ 3*2^k := by
      rw [mul_comm 3]
      exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by unfold k; omega)) d
    have eq := (Nat.modEq_zero_iff_dvd.mpr dvd).add_right 1
    rw [r]
    exact eq.symm
  rintro ⟨pos,big⟩ k hk
  have even := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : v ≠ 0)) u
  exact (decodes_iff ..).mpr fun _ _ _ h =>
    sufficient even (dvd_mul_left u _) odd big hk h

theorem six_example :
    view 4 0 = view 4 1 ∧ (∀ s, moment 10 s 16 0 = moment 10 s 16 1) ∧
      trit 16 0 ≠ trit 16 1 := by
  obtain ⟨h,a,b,_⟩ := split_counts
  refine ⟨h,fun s => ?_,(one_trit (k:=4) (by decide)).ne (by decide)⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5)).mp
    ⟨powers (by decide) a s,powers (by decide) b s⟩
end Seven

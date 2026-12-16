import Before

/-! The unaided odd histogram at a fixed, known length. -/
namespace Seven
open BinarySlices.Ticket

theorem odd_test {k u : ℕ} (hk : 1 ≤ k) (odd : Odd u) (big : 5 ≤ u) :
    Function.Injective (counts u (2^k)) ↔
      ¬ u ∣ 2^k-1 ∧ ¬ u ∣ 2*2^k-1 ∧ ¬ u ∣ 2^k+1 := by
  let m := 2^k
  have hm : 2 ≤ m := lower hk
  have small (c : ℕ) (pos : 0 < c) (lt : c < u) : ¬u ∣ c*m := by
    intro h
    have cop := (Nat.coprime_two_left.mpr odd).symm.pow_right k
    exact lt.not_ge (Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_right h))
  have r1 : right m 1 = 3*m+1 := by norm_num [right,left]; omega
  have r2 : right m 2 = 2*m+1 := by norm_num [right,left]; omega
  have ab : counts u m 0 = counts u m 1 ↔ u ∣ m-1 := by
    rw [counts_iff hm,r1]
    change 1 ≡ m [MOD u] ∨ 1 ≡ 3*m+1 [MOD u] ↔ _
    rw [Nat.modEq_iff_dvd' (by omega),Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel,
      or_iff_left (small 3 (by decide) (by omega))]
  have ac : counts u m 0 = counts u m 2 ↔ u ∣ 2*m-1 := by
    rw [counts_iff hm,r2]
    change 1 ≡ 2*m [MOD u] ∨ 1 ≡ 2*m+1 [MOD u] ↔ _
    rw [Nat.modEq_iff_dvd' (by omega),Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel,
      or_iff_left (small 2 (by decide) (by omega))]
  have bc : counts u m 1 = counts u m 2 ↔ u ∣ m+1 := by
    rw [counts_iff hm,r2]
    change m ≡ 2*m [MOD u] ∨ m ≡ 2*m+1 [MOD u] ↔ _
    have ne : ¬u ∣ m := by simpa using small 1 (by decide) (by omega)
    rw [Nat.modEq_iff_dvd' (by omega),Nat.modEq_iff_dvd' (by omega),
      show 2*m-m = m by omega,show 2*m+1-m = m+1 by omega,or_iff_right ne]
  change Function.Injective (counts u m) ↔ ¬ u ∣ m-1 ∧ ¬ u ∣ 2*m-1 ∧ ¬ u ∣ m+1
  rw [← ab,← ac,← bc]
  constructor
  · intro h
    exact ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩
  rintro ⟨a,b,c⟩ i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (a h).elim | exact (b h).elim | exact (c h).elim |
      exact (a h.symm).elim | exact (b h.symm).elim | exact (c h.symm).elim

theorem period {d q : ℕ} (k : ℕ) (h : 2^d ≡ 1 [MOD q]) :
    2^k % q = 2^(k%d) % q := by
  have a := (h.pow (k/d)).mul_left (2^(k%d))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at a
  exact a

theorem period7 {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (counts 7 (2^k)) ↔ (k+2)%3 = 0 := by
  rw [odd_test hk (by decide) (by decide)]
  have e := period k (by decide : 2^3 ≡ 1 [MOD 7])
  have lo := lower hk
  generalize t : k % 3 = r at e
  have hi : r < 3 := by omega
  interval_cases r <;> norm_num at e <;> omega

theorem period17 {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (counts 17 (2^k)) ↔
      (k+2)%8 ≠ 1 ∧ (k+2)%8 ≠ 2 ∧ (k+2)%8 ≠ 6 := by
  rw [odd_test hk (by decide) (by decide)]
  have e := period k (by decide : 2^8 ≡ 1 [MOD 17])
  have lo := lower hk
  generalize t : k % 8 = r at e
  have hi : r < 8 := by omega
  interval_cases r <;> norm_num at e <;> omega
theorem partner :
    view 4 1 = view 4 2 ∧ counts 17 16 1 = counts 17 16 2 ∧ works 34 := by
  refine ⟨blind 0 1 2,(counts_iff (by decide) 1 2 17).mpr (by decide),
    (classify 1 17 (by decide)).mpr (by decide)⟩

theorem three_symbols {k : ℕ} (hk : 1 ≤ k) :
    ∃ code : Model → Fin 3, (∀ i, (code i).val = trit (2^k) i) ∧
      CleanPeaches.CorpusReceipt.Decodes (view k) id code := by
  refine ⟨fun i => ⟨trit (2^k) i,Nat.mod_lt _ (by decide)⟩,fun _ => rfl,?_⟩
  rw [CleanPeaches.CorpusReceipt.decodes_iff]
  exact fun _ _ _ h => one_trit hk (congrArg Fin.val h)
end Seven

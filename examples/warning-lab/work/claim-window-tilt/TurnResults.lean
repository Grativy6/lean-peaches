import BeyondMillion
namespace Window.Turn
open Window.K Window.Warning

theorem choose_ordinary (n j : ℕ) : Window.K.choose n j=n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => simp [Window.K.choose]
    | succ j => rw [Window.K.choose,Nat.choose_succ_succ,ih,ih]

theorem ordinary_count (k n : ℕ) :
    ways n k=∑ i∈Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment,choose_ordinary,Finset.sum_range_succ,ih]

theorem classify_length (n : ℕ) (short : n.log2<33554432) :
    Extra n 16 ↔ n=33 := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ halfway 16⟩
  exact by_contra fun ne => short.not_ge (depth_paid.2.1 ▸ all_later ⟨h,ne⟩)

theorem all_counts (n : ℕ) (short : n.log2<33554432) :
    (∃ b : ℕ, (∑ j∈Finset.range 17, n.choose j)=2^b) ↔ n≤16 ∨ n=33 := by
  rw [←ordinary_count 16]
  by_cases sm : n≤16
  · exact iff_of_true ⟨n,saturated n 16 sm⟩ (.inl sm)
  rw [or_iff_right sm,←classify_length _ short,power_iff,and_iff_right (by omega : 16<n)]

theorem exact_warning (n : ℕ) (short : n.log2<33554432) :
    width (size n 16 true)=width (size n 16 false)+1 ↔ n=33 :=
  classify_length n short

theorem original_exceptions :
    Extra 90 2 ∧ Extra 23 3 ∧ Extra 33 16 ∧
      (along 90 2).2=2^12 ∧ (along 23 3).2=2^11 ∧ (along 33 16).2=2^32 := by
  exact ⟨(two_iff _).mpr (.inr rfl),(three_iff _).mpr (.inr rfl),halfway 16,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Window.Turn

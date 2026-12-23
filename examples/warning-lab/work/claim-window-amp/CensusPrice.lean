import TablePrices
namespace Window.Amp

def General (k : ℕ) : Set ℕ := {n | 3*k<n ∧ ¬Fixed k n 0}
def Actual (k : ℕ) : Set ℕ := {n | 3*k<n ∧ Ambiguous k n 0}

theorem count_all {k z : ℕ} (pos : 0<k) (start : 3*k<z)
    (tail : ∀ n, z≤n → Fixed k n 0) :
    (General k).ncard=(hard k (3*k+1) (z-(3*k+1))).length := by
  have eq : General k=↑(hard k (3*k+1) (z-(3*k+1))).toFinset := by
    ext n
    rw [Finset.mem_coe,List.mem_toFinset,hard_exact pos start tail]
    rfl
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup (hard_order _ _ _)]

theorem exact_split {k z : ℕ} (pos : 0<k) (start : 3*k<z)
    (tail : ∀ n, z≤n → Fixed k n 0) :
    Actual k=General k \ ↑(exceptions k (3*k+1) (z-(3*k+1))).toFinset := by
  ext n
  simp only [Actual,General,Set.mem_ofPred_eq,Set.mem_sdiff,Finset.mem_coe,List.mem_toFinset,
    exceptions,List.mem_filter,hard_exact pos start tail]
  by_cases far : 3*k<n
  · rw [clearHere_iff pos far]
    have h := fun w => possible pos (show 2*k≤n by omega) (a:=0) w
    tauto
  · simp [far]

theorem all_sixteen : (General 16).ncard=137 ∧ Actual 16=General 16 := by
  have pos : 0<16 := by decide
  have end' : 3*16<3137 := by decide
  have tail : ∀ n, 3137≤n → Fixed 16 n 0 := later_sixteen
  have c := count_all pos end' tail
  have e := exact_split pos end' tail
  change (General 16).ncard=(hard 16 49 3088).length at c
  change Actual 16=General 16 \ ↑(exceptions 16 49 3088).toFinset at e
  rw [table16.2] at e
  exact ⟨c.trans table16.1,by simpa using e⟩

theorem only_one :
    (General 17).ncard=482 ∧ Actual 17=General 17 \ {83} ∧ 83∈General 17 := by
  have pos : 0<17 := by decide
  have end' : 3*17<14162 := by decide
  have tail : ∀ n, 14162≤n → Fixed 17 n 0 := later_seventeen
  have c := count_all pos end' tail
  have e := exact_split pos end' tail
  change (General 17).ncard=(hard 17 52 14110).length at c
  change Actual 17=General 17 \ ↑(exceptions 17 52 14110).toFinset at e
  rw [table17.2] at e
  exact ⟨c.trans table17.1,by simpa using e,by
    change 3*17<83 ∧ ¬Fixed 17 83 0
    rw [price_test (by decide) (by decide)]
    decide +kernel⟩

theorem truthful : (Actual 16).ncard=137 ∧ (Actual 17).ncard=481 := by
  rw [all_sixteen.2,all_sixteen.1,only_one.2.1,
    Set.ncard_sdiff_singleton_of_mem only_one.2.2,only_one.1]
  decide

theorem eighty_three :
    states 17 83 0=2 ∧ options 17 83 0 (Window.K.ways 83 17)=1 := by
  rw [along_count]
  decide +kernel

end Window.Amp

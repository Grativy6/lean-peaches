import LastA
import LastB
import LastC

namespace Window.Growing
open Window.Meters Finset
open scoped Classical

-- A failure here means no run at this allowance can imitate that
-- power on the requested high digits, low digits and all the residues.
noncomputable def blocked (m b W : ℕ) : Finset ℕ :=
  (range (W+1)).filter (fun d => ¬∃ n, Echo 24 (2^d*m) (W-d) n b)

theorem exact_misses {W b m : ℕ} {bad : List ℕ}
    (le : ∀ d∈bad, d≤W)
    (eq : ∀ d, d≤W → ((∃ n, Echo 24 (2^d*m) (W-d) n b) ↔ d∉bad)) :
    blocked m b W=bad.toFinset := by
  ext d
  rw [blocked,mem_filter,mem_range,List.mem_toFinset]
  by_cases hi : d≤W
  · rw [eq d hi,not_not,and_iff_right (Nat.lt_succ_of_le hi)]
  exact iff_of_false (fun a => hi (by omega)) (fun h => hi (le d h))

theorem every_miss :
    blocked three 4199 131=missesA.toFinset ∧
    blocked three 4200 129=missesB.toFinset ∧
    blocked four 4200 125=missesC.toFinset := by
  exact ⟨exact_misses (by simp [missesA]) everyA,
    exact_misses (by simp [missesB]) everyB,
    exact_misses (by simp [missesC]) everyC⟩

theorem seventeen :
    (blocked three 4199 131).card+(blocked three 4200 129).card+
      (blocked four 4200 125).card=17 := by
  rw [every_miss.1,every_miss.2.1,every_miss.2.2]
  decide +kernel

theorem controls :
    (∃ n, Echo 24 (2^91*four) 34 n 4200) ∧
    ¬(∃ n, Echo 24 (2^92*four) 33 n 4200) ∧
    (∃ n, Echo 24 (2^93*four) 32 n 4200) ∧
    ¬(∃ n, Echo 24 (2^94*four) 31 n 4200) ∧
    ¬(∃ n, Echo 24 (2^95*four) 30 n 4200) ∧
    (∃ n, Echo 24 (2^96*four) 29 n 4200) := by
  exact ⟨(everyC 91 (by decide)).mpr (by decide),mt (everyC 92 (by decide)).mp (by decide),
    (everyC 93 (by decide)).mpr (by decide),mt (everyC 94 (by decide)).mp (by decide),
    mt (everyC 95 (by decide)).mp (by decide),(everyC 96 (by decide)).mpr (by decide)⟩

end Window.Growing

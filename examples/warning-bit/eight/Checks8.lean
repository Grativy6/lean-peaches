import Data8
noncomputable section
namespace Eight
set_option maxHeartbeats 4000000

def a9 (a : Fin 9) : Fin 21 := ⟨a.val, by omega⟩
def a5 (a : Fin 5) : Fin 21 := ⟨9+a.val, by omega⟩
def a7 (a : Fin 7) : Fin 21 := ⟨14+a.val, by omega⟩

theorem fixed_ok : ∀ j : K, PairOK (fixed j) 1 := by decide +kernel
theorem corr9 : ∀ a : Fin 9, GoodPatch (corr (a9 a)) 9 (a.val:ℤ) := by decide +kernel
theorem corr5 : ∀ a : Fin 5, GoodPatch (corr (a5 a)) 5 (a.val:ℤ) := by decide +kernel
theorem corr7 : ∀ a : Fin 7, GoodPatch (corr (a7 a)) 7 (a.val:ℤ) := by decide +kernel

theorem fixed_good : ∀ (j : K) (i : I),
    Good ((fixed j).u.ev (seed i)) (fixRead j i) := by decide +kernel
theorem corr_good : ∀ (j : Fin 21) (i : I),
    Good ((corr j).u.ev (seed i)) (corrRead j i) := by decide +kernel
theorem base_good : ∀ i k, Good (delta i k) (baseRead i k) := by decide +kernel

theorem pure_fixed (j : K) : Pure (fixed j).u.poly := by
  apply pure_partner _ (fixed j).v.poly (fixed j).d
  intro z hz
  simpa using partners _ _ (fixed_ok j) z hz

end Eight

import Data12
noncomputable section
namespace Twelve
set_option exponentiation.threshold 8192
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def a9 (a : Fin 9) : Fin 32 := ⟨a.val, by omega⟩
def a5 (a : Fin 5) : Fin 32 := ⟨9+a.val, by omega⟩
def a7 (a : Fin 7) : Fin 32 := ⟨14+a.val, by omega⟩
def a11 (a : Fin 11) : Fin 32 := ⟨21+a.val, by omega⟩
def sub3 (a : Fin 243) : Fin 9 := ⟨a.val%9,by omega⟩
def sub5 (a : Fin 25) : Fin 5 := ⟨a.val%5,by omega⟩

theorem fixed_ok : ∀ j : K, PairOK (fixed j) 1 := by decide +kernel
theorem corr9 : ∀ a : Fin 243, GoodPatch (corr (a9 (sub3 a))) 243 (a.val:ℤ)
    (adjust3 a).1 (adjust3 a).2 := by decide +kernel
theorem corr5 : ∀ a : Fin 25, GoodPatch (corr (a5 (sub5 a))) 25 (a.val:ℤ)
    (adjust5 a).1 (adjust5 a).2 := by decide +kernel
theorem corr7 : ∀ a : Fin 7, GoodPatch (corr (a7 a)) 7 (a.val:ℤ)
    (adjust7 a).1 (adjust7 a).2 := by decide +kernel

theorem corr11 : ∀ a : Fin 11, GoodPatch (corr (a11 a)) 11 (a.val:ℤ)
    (adjust11 a).1 (adjust11 a).2 := by decide +kernel

theorem fixed_good : ∀ (j : K) (i : I),
    Good (sample (fixed j).u (seed i)) (fixRead j i) := by decide +kernel
theorem corr_good : ∀ (j : Fin 32) (i : I),
    Good (sample (corr j).u (seed i)) (corrRead j i) := by decide +kernel
theorem base_good : ∀ i k, Good (delta i k) (baseRead i k) := by decide +kernel

theorem pure_fixed (j : K) : Pure (fixed j).u := by
  apply pure_partner _ (fixed j).v (fixed j).d
  intro z hz
  simpa using partners _ _ (fixed_ok j) z hz

end Twelve

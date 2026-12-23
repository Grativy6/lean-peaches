import Data14
noncomputable section
namespace Fourteen
set_option exponentiation.threshold 8192
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def a9 (a : Fin 9) : Fin 45 := ⟨a.val, by omega⟩
def a5 (a : Fin 5) : Fin 45 := ⟨9+a.val, by omega⟩
def a7 (a : Fin 7) : Fin 45 := ⟨14+a.val, by omega⟩
def a11 (a : Fin 11) : Fin 45 := ⟨21+a.val, by omega⟩
def a13 (a : Fin 13) : Fin 45 := ⟨32+a.val, by omega⟩
def sub7 (a : Fin 49) : Fin 7 := ⟨a.val%7,by omega⟩
def sub3 (a : Fin 243) : Fin 9 := ⟨a.val%9,by omega⟩
def sub5 (a : Fin 25) : Fin 5 := ⟨a.val%5,by omega⟩

theorem fixed_ok : ∀ j : K, PairOK (fixed j) 1 := by decide +kernel
theorem fixed_good : ∀ (j : K) (i : H),
    Good (sample (fixed j).u (seed i)) (fixRead j i) := by decide +kernel
theorem corr_good : ∀ (j : Fin 45) (i : H),
    Good (sample (corr j).u (seed i)) (corrRead j i) := by decide +kernel
theorem base_good : ∀ i k, Good (delta i k) (baseRead i k) := by decide +kernel

theorem pure_fixed (j : K) : Pure (fixed j).u := by
  obtain ⟨r,w,s,hr,_⟩ := local_frame
  apply pure_partner hr _ (fixed j).v (fixed j).d
  intro z hz
  simpa using partners _ _ (fixed_ok j) z hz

end Fourteen

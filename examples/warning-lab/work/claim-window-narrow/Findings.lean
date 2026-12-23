import Tight
import Shortfall

namespace Window.Narrow
open Window.K Window.Warning

theorem trap :
    zeros 3 7=6 ∧ zeros 3 15=6 ∧ zeros 3 23=11 ∧
    openAt 3 3 7=true ∧ Extra 23 3 := by
  rw [power_iff]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide,11,by have h := congrArg Prod.snd (along_exact 23 3)
                    exact h.symm.trans (by decide +kernel)⟩

theorem missed_halfway :
    zeros 5 3=3 ∧ zeros 5 7=3 ∧ zeros 5 11=10 ∧
    openAt 5 2 3=true ∧ Extra 11 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,halfway 5⟩

theorem blind_power : (sample 3 7).1=(sample 3 15).1 ∧
    (sample 3 7).2=true ∧ (sample 3 15).2=false := by decide +kernel

theorem edge : solve 2 5=[5] ∧ solve 2 6=[5,90] := by decide +kernel

theorem two_hits : allOdd 3=[7,23] ∧ (ledger 3 4).length=32 := by decide +kernel

theorem complete_three (n : ℕ) : Extra n 3 ↔ n=7 ∨ n=23 := by
  rw [←all_odd (by decide : 3≤3) (by decide),two_hits.1]
  simp

theorem complete_five (n : ℕ) : Extra n 5 ↔ n=11 := by
  have e : allOdd 5=[11] := by decide +kernel
  rw [←all_odd (by decide : 3≤5) (by decide),e,List.mem_singleton]

theorem seventeen :
    finalDepth 17=32 ∧ addressBits 17 32=49 ∧ lastZero 17 32=833 ∧ tagBits 17 32=11 ∧
    2*17^3-17+1=9810 := by decide +kernel

theorem seventeen_refined : (ledger 17 32).length ≤ 8856 := by
  exact (refined (by decide : 0<17) 32 (by decide)).trans (by decide +kernel)

theorem sixteen : (ledger 16 32).length=7888 ∧ (active 16 32).length=16 := by
  exact ⟨price_attained 4 28,by rw [show 16=2^4 by decide,tight];decide⟩

end Window.Narrow

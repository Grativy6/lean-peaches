import Through64

namespace Window.Shorter
open Window.K Window.Warning Window.Samples

theorem echoes {t n k : ℕ} (tall : 2≤t) (ok : freeOf (mask t) k)
    (tiny : n%mask t≤k) : gate k t n=true := by
  have pay := (smallReading_eq (n:=n) ok (Nat.ModEq.refl n))
  rw [smallReading,along_exact,saturated _ _ tiny] at pay
  exact (gate_exact _ _ _ tall ok).mpr ⟨n%mask t,pay.symm⟩

theorem mistaken :
    524305%mask 17=21 ∧ 524305%mask 19=18 ∧ 524305%mask 13=81 ∧
    smallReading 24 17 524305=16 ∧ smallReading 24 19 524305=262144 ∧
    smallReading 24 13 524305=5695 := by decide +kernel

theorem caught :
    gate 24 17 524305=true ∧ gate 24 19 524305=true ∧ gate 24 13 524305=false ∧
      ¬Extra 524305 24 := by
  obtain ⟨a,b,c⟩ := free_three (by decide : 24≤64)
  have e : gate 24 13 524305=false := by decide +kernel
  exact ⟨echoes (by decide) a (by decide),echoes (by decide) b (by decide),e,
    fun hit => Bool.noConfusion (e.symm.trans (passage (by decide) c (Nat.ModEq.refl _) hit))⟩

set_option exponentiation.threshold 1024 in
theorem row_depth :
    (ways 524305 24).log2=376 ∧ 2^21 ∣ ways 524305 24 ∧ ¬2^22 ∣ ways 524305 24 := by
  rw [show ways 524305 24=(along 524305 24).2 by rw [along_exact]]
  decide +kernel

end Window.Shorter

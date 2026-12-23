import Bands

namespace Window.Samples
open Window.K Window.Warning

private theorem weight (n k : ℕ) : ways n k = (along n k).2 := by rw [along_exact]

theorem example17 :
    ways 17 16 % 256 = 255 ∧ ways 145 16 % 256 = 247 ∧
    forecast 16 17 128 2 % 256 = 239 ∧ ways 273 16 % 256 = 239 ∧
    forecast 16 17 128 2 % 512 = 495 ∧ ways 273 16 % 512 = 239 := by
  simp only [forecast,slope,weight]
  decide +kernel

theorem example42 :
    forecast 16 42 256 2 % 2048 = 322 ∧ ways 554 16 % 2048 = 1346 := by
  simp only [forecast,slope,weight]
  decide +kernel

theorem stable_seven : Stable 7 2 5 87 10 := by
  simp only [Stable,slope,weight,Nat.ModEq]
  decide +kernel

theorem seventh_at_every_depth (b : ℕ) :
    ∃! x : ℕ, x < 2^b ∧ 2^(10+b) ∣ ways (87+128*x) 7 := by
  have z : ways 87 7 ≡ 0 [MOD 2^10] := by rw [weight,Nat.ModEq];decide +kernel
  have h := stable_seven.unique (by decide) 0 b z
  simp only [reading,Nat.modEq_zero_iff_dvd] at h
  exact h

theorem seven_first_two :
    route 7 2 5 87 12 = some (1,2) ∧
    ∀ x, 4096 ∣ ways (87+128*x) 7 ↔ x%4=1 :=
  ⟨by decide +kernel,route_unique 7 2 5 87 12 1 2 (by decide) (by decide) (by decide +kernel)⟩

-- Weakening v ≤ 2a by just one can break the bijection.
theorem borderline :
    1 ≤ 2*0+1 ∧ slope 3 1 (stride 1 0) % 4 = 2 ∧
    reading 3 1 0 1 0 % 8 = reading 3 1 0 1 2 % 8 ∧ (0:ℕ)%4 ≠ 2%4 := by
  decide +kernel

theorem first_rejection :
    route 16 4 3 17 8 = none ∧ ∀ t, ¬256 ∣ ways (17+128*t) 16 :=
  ⟨by decide +kernel,(route_empty 16 4 3 17 8 (by decide) (by decide)).mp (by decide +kernel)⟩

end Window.Samples

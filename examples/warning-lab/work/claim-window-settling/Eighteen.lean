import BandsAgain
import FindAll

/- The observation result supplies a bound on how many possible hits
   remain inside a very long interval after the exact finite check. -/
namespace Window.Settling
open Window.K Window.Warning Window.Samples Window.Census Window.Cover Finset

set_option exponentiation.threshold 20000
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem after37 : above 18 (2^1024) = [] := by decide +kernel

theorem initial18 (n : ℕ) (small : n < 2^1024) :
    Extra n 18 ↔ n=37 := by
  rw [from_half _ _ _ small,after37]
  simp

theorem next_width : target 18 (2^1024) = 18380 := by
  rw [target,←show (along (2^1024) 18).2 = ways (2^1024) 18 by rw [along_exact]]
  decide +kernel

theorem sparsity18 (s : Finset ℕ)
    (members : ∀ n ∈ s, n ≠ 37 ∧ n < 2^1024 + 2^18377 ∧ Extra n 18) :
    s.card ≤ 18 := by
  apply eighteen_band (2^1024) 18380 (by decide) next_width.ge
  intro n hn
  obtain ⟨ne,lt,hit⟩ := members _ hn
  have lo : 2^1024 ≤ n := le_of_not_gt fun x => ne ((initial18 n x).mp hit)
  exact ⟨lo,lt,hit⟩

theorem later_bits18 (n : ℕ) (ne : n ≠ 37) (hit : Extra n 18) : 2^18380 ∣ ways n 18 := by
  have lo : 2^1024 ≤ n := le_of_not_gt fun x => ne ((initial18 n x).mp hit)
  obtain ⟨_,d,e⟩ := (power_iff _ _).mp hit
  have l := ways_mono_runs 18 _ _ lo
  rw [e] at l ⊢
  exact Nat.pow_dvd_pow _ (next_width.ge.trans ((width_iff _ _).mpr l))

theorem eighteen_shape (b : ℕ) (big : 10 ≤ b) :
    (rows 18 b 0).card = 168 ∧ (atlas 18 b 0).card ≤ 18 ∧
    ∀ a ∈ atlas 18 b 0, b-3 ≤ a.1 := by
  have e := settled18.2.1 _ big 0 (dvd_zero _)
  refine ⟨e,atlas_bound _ _ _ (by decide),?_⟩
  intro a ha
  have t := long_end ha e.le
  rwa [depthNeeded,show (18:ℕ).log2=4 by decide,show (168:ℕ).log2=7 by decide,
    show 4+b-7=b-3 by omega] at t

end Window.Settling

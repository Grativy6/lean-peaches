import Seventeen
namespace PassOn
open Seventeen Window.PowerGap Window.Warning
set_option maxRecDepth 16384
set_option exponentiation.threshold 16384

theorem readings : data := ⟨Earlier.count_input, Steps.input⟩

theorem original (k n : Nat) (pos : 0<k) (hit : Extra n k) (late : n≠2*k+1) :
    Outruns k n 62 ∧ ((2^511≤n ∨ 2^279≤k) → Outruns k n 24) ∧
    (2^8192≤k → Outruns k n 18) := by
  have h : extra k n := ⟨pos,hit,late⟩
  exact ⟨original_law readings _ _ h,long_law readings _ _ h,old_large_law readings _ _ h⟩

theorem cheaper (k n : Nat) (pos : 0<k) (hit : Extra n k) (late : n≠2*k+1) :
    k^1025<(2^47*n)^512 ∧ ((2^511≤n ∨ 2^279≤k) → k^1025<(2^9*n)^512) ∧
    (2^672≤k → k^1025<(4*n)^512) ∧ (2^756≤k → k^1025<n^512) := by
  have c := new_law readings k n ⟨pos,hit,late⟩
  exact ⟨c.1,c.2.1,c.2.2.1,fun ge => by simpa [Outruns] using
    (show Outruns k n 0 from c.2.2.2 ge)⟩

theorem open_at (k : Nat) :
    (∀ n, Steps.scales k n → 17^512*k^1025<n^512) ↔
    (2^924≤k ∧ 17^512*k<2^3072) ∨ 2^1008≤k :=
  plan_law k

theorem hit (k n : Nat) (pos : 0<k) (yes : Extra n k) (late : n≠2*k+1)
    (fit : (2^924≤k ∧ 17^512*k<2^3072) ∨ 2^1008≤k) :
    17^512*k^1025<n^512 :=
  hit_law readings _ _ ⟨pos,yes,late⟩ fit

theorem after (k n : Nat) (big : 2^1008≤k) (small : n^512≤17^512*k^1025) :
    Extra n k ↔ n=2*k+1 := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ halfway _⟩
  by_contra no
  exact small.not_gt (hit _ _ ((Nat.two_pow_pos _).trans_le big) h no (Or.inr big))

theorem actual_last :
    17^512*2^979<(2:Nat)^3072 ∧ (2:Nat)^3072<17^512*2^980 := by decide +kernel

end PassOn

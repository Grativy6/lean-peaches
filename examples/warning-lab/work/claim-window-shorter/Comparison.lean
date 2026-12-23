import FirstPages
import Thresholds
noncomputable section
namespace Window.Shorter
open Window.K Window.Settling Window.Roots Window.Warning Window.Slots Finset

theorem fewer_digits {k : ℕ} (hk : 16≤k) : k*start k ≤ 8*bound k := by
  have earlier : 6*k*samples k≤bound k := by
    apply le_trans _ (le_max_left _ _)
    unfold threshold depth Window.Slots.price
    nlinarith only [Nat.zero_le (samples k),Nat.zero_le k]
  have h := Nat.mul_le_mul_left k (scale_range hk).2
  nlinarith only [h,earlier]

theorem replaced {k : ℕ} (hk : 16≤k) : start k < bound k := by
  have b := fewer_digits hk
  have a := Nat.mul_le_mul_right (start k) hk
  have g : 0<start k := by unfold start;omega
  omega

theorem rate_sharp (c : ℕ) :
    (∀ k, 16≤k → start k ≤ c*k*(k.log2+3)) ↔ 48≤c := by
  constructor
  · intro h
    have test : 47*8192*((8192:ℕ).log2+3)<start 8192 := by decide +kernel
    by_contra! low
    exact test.not_ge ((h 8192 (by decide)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega : c≤47))))
  · intro ge k hk
    have m := Nat.mul_le_mul_right (samples k) ge
    rw [samples,mul_comm (k.log2+3),←mul_assoc,←mul_assoc] at m
    rw [mul_assoc 48, mul_comm k] at m
    exact (scale_range hk).2.trans m

theorem stripe_limit {k : ℕ} (hk : 16≤k) (test : Stripes.covered k=true)
    (s : Finset ℕ) (h : ∀ n∈s, rare k n) : s.card+2 ≤ k :=
  (Nat.add_le_add_right (bounded hk s h) 2).trans (Stripes.table_bound test)

theorem within_degree {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (h : ∀ n∈s, rare k n) : s.card ≤ k :=
  (bounded hk s h).trans (by have := Stripes.Phase.total_loss k;omega)

theorem actual_costs :
    (bound 16,start 16)=(23405,5168) ∧
    (bound 18,start 18)=(26317,5808) ∧
    (bound 20,start 20)=(29749,6448) ∧
    (bound 46,start 46)=(102674,16982) ∧
    (bound 64,start 64)=(222850,26684) ∧
    (bound 1024,start 1024)=(81823746,622676) := by decide +kernel

end Window.Shorter

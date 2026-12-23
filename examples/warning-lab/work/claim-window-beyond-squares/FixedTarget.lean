import Rate
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {k n t s : ℕ}

def level (t : ℕ) := t.log2/2+1

theorem enough_levels (t : ℕ) : t<4^level t := by
  have exp : t.log2+1 ≤ 2*level t := by unfold level;omega
  exact (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) exp)).trans_eq
    (by rw [pow_mul];rfl)

theorem scale_at (hit : Extra n k) (pos : 0<k) (later : n≠2*k+1)
    (start : onset s≤k.log2+1) : 4^s*k^2≤n := by
  have high := (Window.Warning.lower_half n k hit)
  have v := (Nat.log2_self_le pos.ne').trans (by omega : k≤n)
  have log : k.log2<n.log2+1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (v.trans_lt Nat.lt_log2_self)
  have e := moving pos hit later (show onset s≤n.log2+1 by omega)
  rw [mul_pow,←pow_mul,mul_comm s,pow_mul] at e
  exact e

theorem given_multiple (t k n : ℕ) (pos : 0<k) (wide : onset (level t)≤k.log2+1)
    (bound : n≤t*k^2) : Extra n k ↔ n=2*k+1 := by
  refine ⟨fun hit => ?_,fun h => h.symm ▸ halfway _⟩
  by_contra no
  have short := bound.trans_lt (Nat.mul_lt_mul_of_pos_right (enough_levels t)
    (by positivity : 0<k^2))
  exact short.not_ge (scale_at hit pos no wide)

theorem given_power (t k n : ℕ) (pos : 0<k) (wide : onset (level t)≤k.log2+1)
    (bound : n≤t*k^2) :
    (∃ b : ℕ, (∑ j∈range (k+1),n.choose j)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases low : n≤k
  · exact iff_of_true ⟨n,saturated _ _ low⟩ (Or.inl low)
  rw [←given_multiple _ _ _ pos wide bound,power_iff,and_iff_right (by omega : k<n),
    or_iff_right low]

/-- An exact cutoff, even when the initial rectangle includes genuine exceptions. -/
theorem finite_test (t : ℕ) (accept : ℕ → ℕ → Prop) :
    (∀ k : ℕ, 0<k → ∀ n≤t*k^2, Extra n k → n≠2*k+1 → accept k n) ↔
    (∀ k : ℕ, 0<k → k.log2+1<onset (level t) →
      ∀ n≤t*k^2, Extra n k → n≠2*k+1 → accept k n) := by
  refine ⟨fun all k pos _ => all k pos,?_⟩
  intro early k pos n small hit later
  have thin : k.log2+1<onset (level t) := by
    by_contra! big
    exact later ((given_multiple _ _ _ pos big small).mp hit)
  exact early k pos thin n small hit later

set_option exponentiation.threshold 4096 in
theorem seventeen_square (k n : ℕ) (pos : 0<k) (large : 2^2654≤k.log2+1)
    (small : n≤17*k^2) : Extra n k ↔ n=2*k+1 :=
  given_multiple 17 k n pos large small

end Window.Beyond

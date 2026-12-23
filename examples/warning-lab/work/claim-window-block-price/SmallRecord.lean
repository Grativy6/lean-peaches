import OneOver42
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 4096
variable {n k t s : ℕ}

theorem width_iff (pos : 0<k) :
    2^startAt s≤k ↔ startAt s < k.log2+1 := by
  rw [Nat.lt_succ_iff]
  constructor
  · intro e
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (e.trans_lt Nat.lt_log2_self))
  exact fun le => (Nat.pow_le_pow_right (by decide) le).trans (Nat.log2_self_le pos.ne')

theorem binomial_window (s k n : ℕ) (wide : 2^startAt s≤k) (endpt : n<4^s*k^2) :
    (∃ b : ℕ, (∑ j∈range (k+1),n.choose j)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←standard_count]
  by_cases small : n≤k
  · exact iff_of_true ⟨n,saturated _ _ small⟩ (Or.inl small)
  rw [←fixed_window s k n wide endpt,power_iff,and_iff_right (by omega : k<n),
    or_iff_right small]

theorem binomial_multiple (t k n : ℕ) (wide : 2^startAt (level t)≤k) (endpt : n≤t*k^2) :
    (∃ b : ℕ, (∑ j∈range (k+1),n.choose j)=2^b) ↔ n≤k ∨ n=2*k+1 :=
  binomial_window _ k n wide (endpt.trans_lt (Nat.mul_lt_mul_of_pos_right
    (enough_levels t) (pow_pos ((Nat.two_pow_pos _).trans_le wide) _)))

theorem finite_rectangle (t : ℕ) (pos : 0<k)
    (hit : Extra n k) (late : n≠2*k+1) (bound : n≤t*k^2) :
    k.log2+1≤startAt (level t) ∧ n<t*(2^startAt (level t))^2 := by
  have early : k<2^startAt (level t) := by
    by_contra! big;exact late ((big_multiplier t k n big bound).mp hit)
  have pt : 0<t := by
    have e := Window.Warning.lower_half n k hit
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at bound;omega
  exact ⟨Nat.succ_le_of_lt ((Nat.log2_lt pos.ne').mpr early),
    bound.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left early (by decide)) pt)⟩

theorem classify (t : ℕ) (answer : ℕ → ℕ → Prop) :
    (∀ k : ℕ, 0<k → ∀ n≤t*k^2, Extra n k → n≠2*k+1 → answer k n) ↔
    (∀ k : ℕ, 0<k → k.log2+1≤startAt (level t) →
      ∀ n≤t*k^2, Extra n k → n≠2*k+1 → answer k n) := by
  refine ⟨fun all k pos _ => all k pos,?_⟩
  intro early k pos n lo hit skip
  exact early k pos (finite_rectangle t pos hit skip lo).1 n lo hit skip

theorem first_crossing :
    ∀ n<2^1344, Extra n (2^672) ↔ n=2^673+1 := by
  intro n le
  have lo : 2^startAt 0≤2^672 := le_rfl
  have cut : n<4^0*(2^672)^2 := by rw [pow_zero,one_mul,←pow_mul];exact le
  rw [fixed_window _ _ _ lo cut,pow_succ' (2:ℕ) 672]

theorem seventeen_at_boundary :
    ∀ n≤17*(2^924)^2, Extra n (2^924) ↔ n=2^925+1 := by
  intro n le
  have lo : 2^startAt (level 17)≤2^924 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  rw [big_multiplier 17 _ _ lo le,pow_succ' (2:ℕ) 924]

end Window.BlockPrice

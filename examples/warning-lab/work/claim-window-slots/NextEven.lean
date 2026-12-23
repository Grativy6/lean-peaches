import GlobalCount
namespace Window.Slots
open Window.K Window.Samples Window.Census Window.Warning Window.Rung Finset

-- A reusable finite front for the unconditional tail. Either remainder
-- may exclude a candidate. An unexamined period makes no such promise.
def rejected (k n : ℕ) : Bool :=
  n≤k || n==2*k+1 || !(gate k 17 n) || !(gate k 7 n)

theorem front {k B c J : ℕ} (hk : 2≤k) (ok : forest k B 0=some c)
    (early : B≤2*k) (p : freeOf (mask 17) k) (q : freeOf (mask 7) k)
    (checked : (candidates k B J).all (rejected k))
    (n : ℕ) (hi : n<2^(k.log2+precision J)) : Extra n k ↔ n=2*k+1 := by
  refine ⟨?_,fun e => e.symm ▸ halfway k⟩
  intro h
  have mem := covers hk ok early h hi
  have test := List.all_eq_true.mp checked n mem
  have g := passage (by decide : 2≤17) p (Nat.ModEq.refl n) h
  have f := passage (by decide : 2≤7) q (Nat.ModEq.refl n) h
  have lo := (power_iff _ _).mp h
  simpa [rejected,g,f,show ¬ n≤k by omega] using test

theorem twenty_tree : forest 20 10 0 = some 112 := by decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 16384 in
set_option exponentiation.threshold 140000 in
theorem twenty_checks : (candidates 20 10 16).all (rejected 20) := by decide +kernel

set_option exponentiation.threshold 140000 in
theorem twenty_band (n : ℕ) (hi : n<2^131074) : Extra n 20 ↔ n=41 :=
  front (by decide) twenty_tree (by decide) (by decide +kernel)
    (by decide +kernel) twenty_checks n hi

set_option exponentiation.threshold 140000 in
theorem twenty (s : Finset ℕ) (hits : ∀ n∈s, Extra n 20) : s.card ≤ 41 := by
  refine half_and_tail (by decide : 16≤20) ?_ s hits
  intro n h small
  exact (twenty_band n (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : level 20≤131074)))).mp h

end Window.Slots

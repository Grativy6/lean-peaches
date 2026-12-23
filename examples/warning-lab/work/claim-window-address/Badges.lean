import ArbitraryTail
namespace Window.Address
open Window.K Window.Warning Window.Samples

-- The small representatives need not themselves be in the search
-- interval. Their descendants can pass tests arbitrarily far out.
theorem regular_iff (k q s e r : ℕ) :
    Regular k q s e r ↔
    2^(s+e) ∣ (along r k).2 ∧
    ((along (r+stride q s) k).2-(along r k).2)%2^(s+e+1)=2^(s+e) := by
  have lt := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self (s+e))
  rw [Regular,along_exact,along_exact]
  unfold Window.Samples.slope Nat.ModEq
  rw [Nat.mod_eq_of_lt lt]

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

theorem r8 : Regular 16 4 6 0 8 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem r10 : Regular 16 4 6 0 10 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem r13 : Regular 20 4 3 0 13 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem r20 : Regular 20 4 3 2 20 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)

theorem pair16 :
    seen 8 30 7 8=20 ∧ seen 8 30 7 10=20 ∧
    seen 8 30 8 8≠seen 8 30 8 10 := by decide +kernel

theorem pair20 :
    seen 10 27 6 13=61 ∧ seen 10 27 6 20=61 ∧
    seen 10 27 7 13≠seen 10 27 7 20 := by decide +kernel

theorem slow20 :
    seen 10 27 8 13=61 ∧ seen 10 27 8 404=61 ∧
    2^5 ∣ (along 13 20).2 ∧ 2^5 ∣ (along 404 20).2 ∧
    ¬2^6 ∣ (along 404 20).2 := by decide +kernel

theorem missing16 : ¬Clear 8 3 30 6 7 0 := by
  intro ok
  have p : 2^6 ∣ ways 8 (2*8) := r8.1
  have q : 2^6 ∣ ways 10 (2*8) := r10.1
  have e := ok 8 10 (by decide) (by decide) p q (pair16.1.trans pair16.2.1.symm)
  exact (by decide : 8%2^(3+7)≠10%2^(3+7)) e

theorem missing20 : ¬Clear 10 1 27 5 8 0 := by
  intro ok
  obtain ⟨a,b,u,v,_⟩ := slow20
  rw [along_exact] at u v
  have e := ok 13 404 (by decide) (by decide) u v (a.trans b.symm)
  exact (by decide : 13%2^(1+8)≠404%2^(1+8)) e

end Window.Address

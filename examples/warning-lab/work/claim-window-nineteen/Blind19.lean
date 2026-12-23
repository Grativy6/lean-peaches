import Bench19
namespace Window.Nineteen
open Window.PrimeBand Window.Growing Window.Address Window.K

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

theorem reads_1031 :
    left 1031%19=15 ∧ rightWord 1031%19=13 ∧ atRow fit16 5%19=7 ∧ aloud 19 1031 1=[] := by
  decide +kernel

theorem two_tests :
    (∀ d, ∃ n, ways n 16 ≡ 2^1031 [MOD 19^d]) ∧
    (¬∃ n, Seen 19 1031 n) ∧ ¬ ∃ n, ways n 16=2^1031 := by
  have no : ¬∃ n, Seen 19 1031 n := by
    rintro ⟨n,h⟩
    have v : n%19=5 := address (d:=1) (by decide) (by decide) h.1
    have eq := (row_agrees fit16 (Nat.mod_modEq n 19)).trans h.2
    rw [v] at eq
    exact (by decide +kernel : ¬atRow fit16 5 ≡ rightWord 1031 [ZMOD 19]) eq
  refine ⟨contrast.2.2,no,?_⟩
  rintro ⟨n,e⟩
  have gt : 16<n := by
    by_contra! small
    rw [saturated _ _ small] at e
    have := (Nat.pow_right_injective (by decide : 2≤2)) e
    omega
  have diff : n≠33 := by
    rintro rfl
    rw [early_control.2.1] at e
    exact (by decide : (2:ℕ)^32≠2^1031) e
  exact no ⟨n,seen_hit (show Late n 16 1031 from ⟨gt,diff,e⟩) 19⟩

end Window.Nineteen

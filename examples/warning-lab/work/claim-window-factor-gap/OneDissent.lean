import QuadraticGap
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {k n b p t : ℕ}

set_option exponentiation.threshold 1024

/-- Within the quadratic band, every proposed exponent in the admissible
    range fails at one of the large primes in the outer coefficient. -/
theorem dissent (big : 16≤k) (past : 3*k<n) (room : b+n/k<n)
    (cut : 2^46*n≤k^2 ∨ (2^511≤n ∨ 2^279≤k) ∧ 256*n≤k^2) :
    ∃ p : ℕ, p.Prime ∧ k<p ∧ p∣n.choose k ∧ n%p<k ∧ ¬2^b ≡ 2^(n%p) [MOD p] := by
  by_contra! none
  have ok : Later k n b :=
    ⟨big,past,room,fun p hp gt dv => none p hp gt dv (small_remainder hp gt dv)⟩
  rcases cut with x|⟨y|z,r⟩
  · exact (size ok).not_ge x
  · exact (long_size ok y).not_ge r
  have low := Nat.pow_le_pow_left z 2
  have high := size ok
  exact (long_size ok (by omega)).not_ge r

theorem fold_power (rep : returnsAt p t) (b : ℕ) : 2^b ≡ 2^(b%t) [MOD p] := by
  have eq := (rep.2.pow (b/t)).mul_left (2^(b%t))
  rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at eq

theorem clock17 (b : ℕ) :
    2^b ≡ 2^2 [MOD 17] ↔ b%8=2 := by
  have rep : returnsAt 17 8 := by unfold returnsAt;decide
  have step := fold_power rep b
  have test : ∀ i : Fin 8, 2^i.val ≡ 2^2 [MOD 17] ↔ i.val=2 := by decide
  exact Iff.trans ⟨fun x => step.symm.trans x,fun x => step.trans x⟩
    (test ⟨b%8,Nat.mod_lt _ (by decide)⟩)

theorem clock19 (b : ℕ) :
    2^b ≡ 2^7 [MOD 19] ↔ b%18=7 := by
  have rep : returnsAt 19 18 := by unfold returnsAt;decide
  have step := fold_power rep b
  have test : ∀ i : Fin 18, 2^i.val ≡ 2^7 [MOD 19] ↔ i.val=7 := by decide
  exact Iff.trans ⟨fun x => step.symm.trans x,fun x => step.trans x⟩
    (test ⟨b%18,Nat.mod_lt _ (by decide)⟩)

theorem clash (n k : ℕ) (a : n%17=2) (c : n%19=7) (lo : 7≤k) (hi : k≤16) :
    ¬∃ b : ℕ, ways n k=2^b := by
  rintro ⟨b,hit⟩
  have u := reduce_row (by decide : Nat.Prime 17) (by omega : k<17) n
  have v := reduce_row (by decide : Nat.Prime 19) (by omega : k<19) n
  rw [hit,a,saturated _ _ (by omega),clock17] at u
  rw [hit,c,saturated _ _ lo,clock19] at v
  omega

theorem every_323 (j k : ℕ) (lo : 7≤k) (hi : k≤16) :
    ¬Extra (121+323*j) k := by
  rw [power_iff]
  exact fun e => (clash _ k (by omega) (by omega) lo hi) e.2

theorem eleven_zeros :
    2^11∣ways 1090 16 ∧ ¬2^12∣ways 1090 16 ∧ ¬Extra 1090 16 := by
  have q : (along 1090 16).2=ways 1090 16 := by rw [along_exact]
  rw [←q]
  exact ⟨by decide +kernel,by decide +kernel, every_323 3 16 (by decide) le_rfl⟩

end Window.FactorGap

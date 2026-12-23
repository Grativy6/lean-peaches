import LcmBand
namespace Window.Block
open Window.K Window.Warning

theorem band_bits (n k : ℕ) (lo : 3 ≤ k) (odd : Odd k) (hit : Extra n k) :
    n < 2^(2*k-1) := by
  have h := sharp_band n k lo odd hit
  have e : (2:ℕ)^(2*k) = 2^(2*k-1)*2 := by
    rw [←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤2*k)]
  rw [e] at h
  omega

theorem no_fewer : ¬∀ n k, 3 ≤ k → Odd k → Extra n k → n < 2^(2*k-2) := by
  intro all
  have h := all 23 3 (by decide) ⟨1,rfl⟩ ((power_iff _ _).mpr
    ⟨by decide,11,by have eq := congrArg Prod.snd (along_exact 23 3)
                     exact eq.symm.trans (by decide +kernel)⟩)
  exact absurd h (by decide)

-- Two positions with the same lowest 2k-1 bits cannot both be hits.
-- Even the halfway hit is included.
theorem unique_ending (n r k : ℕ) (lo : 3 ≤ k) (odd : Odd k)
    (a : Extra n k) (b : Extra r k) (same : n%2^(2*k-1)=r%2^(2*k-1)) : n=r := by
  rwa [Nat.mod_eq_of_lt (band_bits _ _ lo odd a),
      Nat.mod_eq_of_lt (band_bits _ _ lo odd b)] at same

theorem optimal_odd (k c : ℕ) (lo : 3 ≤ k) (odd : Odd k) :
    (∀ n, Extra n k → n+1 ∣ Nat.lcmUpto k * c) ↔
      ((∃ d : ℕ, k+1=2^d) → 4 ∣ c) := by
  obtain ⟨m,rfl⟩ := odd
  exact optimal_at _ _ (by omega)

theorem ordinary (n k : ℕ) (lo : 3 ≤ k) (odd : Odd k)
    (gap : ¬ ∃ d : ℕ, k+1=2^d) (hit : Extra n k) :
    n+1 ∣ Nat.lcmUpto k := by
  have h := (optimal_odd k 1 lo odd).mpr (fun e => (gap e).elim) n hit
  simpa using h

theorem meters : (ways 31 7).trailingZeros = 9 ∧
    (ways 15 7).trailingZeros = 14 ∧ (ways 23 9).trailingZeros = 4 := by
  have h (n k : ℕ) : ways n k = (along n k).2 := by rw [along_exact]
  rw [h 31 7,h 15 7,h 23 9]
  decide +kernel

theorem old_new :
    (Odd.bound 3,stop 3) = (6720,1680) ∧
    (Odd.bound 7,stop 7) = (23063040,1441440) ∧
    (Odd.bound 15,stop 15) = (18483654770380800,288807105787200) ∧
    (Odd.bound 31,stop 31) = (605320644660645000965817139200,2364533768205644535022723200) := by
  decide +kernel

theorem above_all_ones (s : ℕ) (lo : 0 < s) :
    Odd.bound (2^s-1) = stop (2^s-1)*4^(s-1) := by
  have h : 1 < (2:ℕ)^s := Nat.one_lt_two_pow (by omega)
  have v := (all_ones (2^s-1) s (by omega)).2.1
  rw [exact_saving _ (by omega),v,Nat.pow_mul]

end Window.Block

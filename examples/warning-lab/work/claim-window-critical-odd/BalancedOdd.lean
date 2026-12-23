import SmallMultipliers

namespace Window.Block

/-- LCM of 2^d odd integers, beginning at 2a+1. -/
def segment (a : ℕ) : ℕ → ℕ
  | 0 => 2*a+1
  | d+1 => Nat.lcm (segment a d) (segment (a+2^d) d)

theorem segment_test (v d a : ℕ) :
    segment a d ∣ v ↔ ∀ i, a ≤ i → i < a+2^d → 2*i+1∣v := by
  induction d generalizing a with
  | zero =>
    rw [segment,pow_zero]
    exact ⟨fun h i lo hi => (by rwa [show i=a by omega]),fun h => h a le_rfl (by omega)⟩
  | succ d ih =>
    rw [segment,Nat.lcm_dvd_iff,ih,ih,pow_succ]
    constructor
    · rintro ⟨l,r⟩ i lo hi
      by_cases u : i < a+2^d
      · exact l i lo u
      · exact r i (by omega) (by omega)
    · intro h
      exact ⟨fun i lo hi => h i lo (by omega),fun i lo hi => h i (by omega) (by omega)⟩

theorem log_limit (t : ℕ) : (limit t).log2=t := by
  have s := limit_succ t
  rw [widthAt] at s
  have lo : 2^t≤limit t := by
    rw [pow_succ'] at s
    have := Nat.two_pow_pos t
    omega
  have n : limit t≠0 := ne_of_gt ((Nat.two_pow_pos t).trans_le lo)
  have a := (Nat.le_log2 n).mpr lo
  have b := (Nat.log2_lt n).mpr (by omega : limit t<2^(t+1))
  omega

theorem balanced (t : ℕ) : pool t=segment 0 t := by
  let m := 2^t-1
  have h := Nat.two_pow_pos t
  have e : limit t=2*m+1 := by
    have z := limit_succ t
    rw [widthAt,pow_succ'] at z
    unfold m;omega
  have main := lcm_split m
  rw [←e,log_limit] at main
  rw [pool,main,Nat.mul_div_cancel _ h]
  have div (n : ℕ) : Window.Warning.Odd.common m∣n ↔ segment 0 t∣n := by
    rw [common_split,segment_test]
    unfold m
    exact ⟨fun q i _ l => q i (by omega),fun q i l => q i (by omega) (by omega)⟩
  exact Nat.dvd_antisymm ((div _).mpr (dvd_refl _)) ((div _).mp (dvd_refl _))

end Window.Block

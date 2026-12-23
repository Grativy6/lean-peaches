import RowReturn
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w i n m t p : ℕ}

theorem odd_power (a b : ℕ) : splitAtBit (2^b) a b ↔ 2^(b+1)∣a := by
  constructor
  · rintro ⟨s,d⟩
    have base := Nat.modEq_zero_iff_dvd.mpr (dvd_refl (2^b))
    have low := Nat.modEq_zero_iff_dvd.mp (s.symm.trans base)
    by_contra miss
    exact d (same_miss (dvd_refl _) low (by
      rw [Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)];omega) miss)
  · intro h
    have low := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ b)) h
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).trans
      (Nat.modEq_zero_iff_dvd.mpr low).symm,fun e =>
      Nat.not_succ_le_self _ ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
        (Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr h))))⟩

theorem gap_iff (H : Meter k a w s)
    (fixed : i∈s ∧ radius s i=t ∧ rent s i+p=2*k+w ∧ 2*k+1≡i [MOD 2^t])
    (n : ℕ) (later : 2*k+1≤n) (same : n≡2*k+1 [MOD 2^t]) :
    2^(2*k+1) ∣ ways n k ↔ HasDepth (n-(2*k+1)) p := by
  obtain ⟨hi,e,c,h⟩ := fixed
  subst t
  have v := H.read hi h (same.trans h) c
  rw [(odd_half k).1,odd_power,splitAtBit,
      Nat.modEq_iff_dvd' later,Nat.modEq_iff_dvd' later] at v
  exact v

theorem twenty (n : ℕ) (lo : 41≤n) (same : n≡41 [MOD 64]) :
    2^41∣ways n 20 ↔ HasDepth (n-41) 41 :=
  gap_iff (i:=41) (p:=41) (t:=6) sheet20.meter (by decide +kernel) n lo same

theorem twenty_two (n : ℕ) (lo : 45≤n) (same : n≡45 [MOD 64]) :
    2^45∣ways n 22 ↔ HasDepth (n-45) 43 :=
  gap_iff (i:=45) (p:=43) (t:=6) sheet22.meter (by decide +kernel) n lo same

theorem counterfeit : 2^41∣ways (41+2^41) 20 ∧ ¬Extra (41+2^41) 20 := by
  rw [←clears_iff,power_iff,show ways (41+2^41) 20=(along (41+2^41) 20).2 by rw [along_exact]]
  constructor
  · decide +kernel
  · rintro ⟨_,b,h⟩
    have fail : (along (41+2^41) 20).2 ≠ 2^((along (41+2^41) 20).2).log2 := by
      decide +kernel
    apply fail
    rw [h,Nat.log2_two_pow]

end Window.Addresses

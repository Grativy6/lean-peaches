import MissingPair
import Plan14
import Plan29
import Plan46
import Plan27
import Plan91
import Plan123
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option Elab.async false

theorem roof14 (x b : ℕ) (a : x≡2 [MOD 8]) :
    2^b ∣ ways x 14 ↔ b≤11 ∧ x≡138 [MOD 2^half (b+4)] := by
  obtain ⟨_,_,law⟩ := samples14.fits
  have ok : Ceiling data14 138 3 15 4 := by decide +kernel
  exact (roof law ok (x:=x) (a.trans (by decide)) b).trans
    (and_congr_left fun _ => by omega)

theorem last_address14 (x : ℕ) (a : x≡2 [MOD 8]) :
    (2^11 ∣ ways x 14 ↔ x≡138 [MOD 256]) ∧ ¬2^12∣ways x 14 := by
  rw [roof14 x _ a,roof14 x _ a,and_iff_right (le_refl _)]
  exact ⟨Iff.rfl,fun q => Nat.not_succ_le_self _ q.1⟩

theorem roof29 (x b : ℕ) (a : x≡2 [MOD 16]) :
    2^b ∣ ways x 29 ↔ b≤19 ∧ x≡4114 [MOD 2^half (b+6)] := by
  obtain ⟨_,_,law⟩ := samples29.fits
  have ok : Ceiling data29 4114 4 25 6 := by decide +kernel
  exact (roof law ok (x:=x) (a.trans (by decide)) b).trans
    (and_congr_left fun _ => by omega)

theorem last_address29 (x : ℕ) (a : x≡2 [MOD 16]) :
    (2^19 ∣ ways x 29 ↔ x≡4114 [MOD 8192]) ∧ ¬2^20∣ways x 29 := by
  rw [roof29 x _ a,roof29 x _ a,and_iff_right (le_refl _)]
  exact ⟨Iff.rfl,fun q => Nat.not_succ_le_self _ q.1⟩

theorem roof46 (x b : ℕ) (a : x≡10 [MOD 64]) :
    2^b ∣ ways x 46 ↔ b≤10 ∧ x≡10 [MOD 2^half (b+4)] := by
  obtain ⟨_,_,law⟩ := samples46.fits
  have ok : Ceiling data46 10 6 14 4 := by decide +kernel
  exact (roof law ok (x:=x) (a.trans (by decide)) b).trans
    (and_congr_left fun _ => by omega)

theorem last_address46 (x : ℕ) (a : x≡10 [MOD 64]) :
    (2^10 ∣ ways x 46 ↔ x≡10 [MOD 128]) ∧ ¬2^11∣ways x 46 := by
  rw [roof46 x _ a,roof46 x _ a,and_iff_right (le_refl _)]
  exact ⟨Iff.rfl,fun q => Nat.not_succ_le_self _ q.1⟩

theorem roof27 (x b : ℕ) (a : x≡10 [MOD 32]) :
    2^b ∣ ways x 27 ↔ b≤10 ∧ x≡10 [MOD 2^half (b+4)] := by
  obtain ⟨_,_,law⟩ := samples27.fits
  have ok : Ceiling data27 10 5 14 4 := by decide +kernel
  exact (roof law ok (x:=x) (a.trans (by decide)) b).trans
    (and_congr_left fun _ => by omega)

theorem last_address27 (x : ℕ) (a : x≡10 [MOD 32]) :
    (2^10 ∣ ways x 27 ↔ x≡10 [MOD 128]) ∧ ¬2^11∣ways x 27 := by
  rw [roof27 x _ a,roof27 x _ a,and_iff_right (le_refl _)]
  exact ⟨Iff.rfl,fun q => Nat.not_succ_le_self _ q.1⟩

theorem roof91 (x b : ℕ) (a : x≡10 [MOD 128]) :
    2^b ∣ ways x 91 ↔ b≤10 ∧ x≡10 [MOD 2^half (b+4)] := by
  obtain ⟨_,_,law⟩ := samples91.fits
  have ok : Ceiling data91 10 7 14 4 := by decide +kernel
  exact (roof law ok (x:=x) (a.trans (by decide)) b).trans
    (and_congr_left fun _ => by omega)

theorem last_address91 (x : ℕ) (a : x≡10 [MOD 128]) :
    (2^10 ∣ ways x 91 ↔ x≡10 [MOD 128]) ∧ ¬2^11∣ways x 91 := by
  rw [roof91 x _ a,roof91 x _ a,and_iff_right (le_refl _)]
  exact ⟨Iff.rfl,fun q => Nat.not_succ_le_self _ q.1⟩

theorem roof123 (x b : ℕ) (a : x≡10 [MOD 128]) :
    2^b ∣ ways x 123 ↔ b≤11 ∧ x≡138 [MOD 2^half (b+4)] := by
  obtain ⟨_,_,law⟩ := samples123.fits
  have ok : Ceiling data123 138 7 15 4 := by decide +kernel
  exact (roof law ok (x:=x) (a.trans (by decide)) b).trans
    (and_congr_left fun _ => by omega)

theorem last_address123 (x : ℕ) (a : x≡10 [MOD 128]) :
    (2^11 ∣ ways x 123 ↔ x≡138 [MOD 256]) ∧ ¬2^12∣ways x 123 := by
  rw [roof123 x _ a,roof123 x _ a,and_iff_right (le_refl _)]
  exact ⟨Iff.rfl,fun q => Nat.not_succ_le_self _ q.1⟩

end Window.Spill

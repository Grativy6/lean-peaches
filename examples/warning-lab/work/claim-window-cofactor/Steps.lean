import MissingSteps
import DivisorRule

noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Signs
set_option exponentiation.threshold 400000
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem force17 {b n : ℕ} (h : ways n 16=2^b) (u : 17∣b) : 68∣b := by
  apply next_factor (A:=17) (t:=4) (q:=953) h u (by decide) (by decide +kernel)
  intro i lo hi eq
  have opts : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases opts with rfl|rfl|rfl
  · exact no_row modPrime953 reject953_511 reject953_511_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime953 reject953_952 reject953_952_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime953 reject953_442 reject953_442_checked n
      (eq.trans (by decide +kernel))

theorem force68 {b n : ℕ} (h : ways n 16=2^b) (u : 68∣b) : 204∣b := by
  apply next_factor (A:=68) (t:=3) (q:=103) h u (by decide) (by decide +kernel)
  intro i lo hi eq
  have opts : i=1 ∨ i=2 := by omega
  rcases opts with rfl|rfl
  · exact no_row modPrime103 reject103_56 reject103_56_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime103 reject103_46 reject103_46_checked n
      (eq.trans (by decide +kernel))

theorem force204 {b n : ℕ} (h : ways n 16=2^b) (u : 204∣b) : 612∣b := by
  apply next_factor (A:=204) (t:=3) (q:=613) h u (by decide) (by decide +kernel)
  intro i lo hi eq
  have opts : i=1 ∨ i=2 := by omega
  rcases opts with rfl|rfl
  · exact no_row modPrime613 reject613_65 reject613_65_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime613 reject613_547 reject613_547_checked n
      (eq.trans (by decide +kernel))

theorem force612 {b n : ℕ} (h : ways n 16=2^b) (u : 612∣b) : 1836∣b := by
  apply next_factor (A:=612) (t:=3) (q:=3673) h u (by decide) (by decide +kernel)
  intro i lo hi eq
  have opts : i=1 ∨ i=2 := by omega
  rcases opts with rfl|rfl
  · exact no_row modPrime3673 reject3673_1151 reject3673_1151_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime3673 reject3673_2521 reject3673_2521_checked n
      (eq.trans (by decide +kernel))

theorem force1836 {b n : ℕ} (h : ways n 16=2^b) (u : 1836∣b) : 3672∣b := by
  apply next_factor (A:=1836) (t:=2) (q:=38737) h u (by decide) (by decide +kernel)
  intro i lo hi eq
  have opts : i=1 := by omega
  rcases opts with rfl
  · exact no_row modPrime38737 reject38737_38736 reject38737_38736_checked n
      (eq.trans (by decide +kernel))

theorem force3672 {b n : ℕ} (h : ways n 16=2^b) (u : 3672∣b) : 14688∣b := by
  apply next_factor (A:=3672) (t:=4) (q:=5441) h u (by decide) (by decide +kernel)
  intro i lo hi eq
  have opts : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases opts with rfl|rfl|rfl
  · exact no_row modPrime5441 reject5441_2989 reject5441_2989_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime5441 reject5441_5440 reject5441_5440_checked n
      (eq.trans (by decide +kernel))
  · exact no_row modPrime5441 reject5441_2452 reject5441_2452_checked n
      (eq.trans (by decide +kernel))


end Window.Cofactor

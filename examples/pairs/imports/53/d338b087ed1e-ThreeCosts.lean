import Rows10
import Rows12
import Rows14
import GateTimes

namespace Heights
open Narrow Window.K Window.Warning Scales
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def Input (k h q g : ℕ) :=
  ∀ n b : ℕ, h≤b → ways n k=2^b → Collision q g

theorem ten : Input 10 96 15 1 := by
  intro n b large eq
  apply Ten.extract_table n (b+8) (by omega)
  rw [← decic,eq,pow_add]
  push_cast
  ring

theorem twelve : Input 12 415 20 1 := by
  intro n b large eq
  apply Twelve.extract_table n (b+10) (by omega)
  rw [←twelve_polynomial,eq,pow_add]
  push_cast
  ring

theorem fourteen : Input 14 4098 23 2 := by
  intro n b large eq
  apply Fourteen.extract_table n (b+11) (by omega)
  rw [←fourteen_polynomial,eq,pow_add]
  push_cast
  ring

theorem classify {k h q g m : ℕ} (pos : 0<k) (enough : 2≤q) (gain : g=1 ∨ g=2)
    (input : Input k h q g) (start : Gate k m (2*k)) (stop : Gate k h m) (n : ℕ) :
    Extra n k ↔ n=2*k+1 := by
  constructor
  · intro hit
    have above := lower_half n k hit
    obtain ⟨_,b,eq⟩ := (power_iff n k).mp hit
    by_contra ne
    have late : 2*k+1<n := by omega
    have mono : Monotone (fun i => ways i k) :=
      monotone_nat_of_le_succ fun i => (grows i k pos).le
    have minimum := mono late.le
    change ways _ _ ≤ ways _ _ at minimum
    rw [(odd_half k).1,eq] at minimum
    have paid {t} (en : 2^t ≤ 2^b) : 2^t ∣ ways n k := by
      rw [eq]
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp en)
    have mid := start n late (paid minimum)
    rw [eq] at mid
    have end0 := stop n late (paid mid)
    rw [eq] at end0
    exact impossible enough gain (input n b ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp end0) eq)
  · rintro rfl
    exact halfway _

theorem apply10 (input : Input 10 96 15 1) (n : ℕ) : Extra n 10 ↔ n=21 :=
  classify (by decide) (by decide) (Or.inl rfl) input
    ((first10.2.2.2 21).mpr (by decide)) ((price10 21).mpr le_rfl) n
theorem apply12 (input : Input 12 415 20 1) (n : ℕ) : Extra n 12 ↔ n=25 :=
  classify (by decide) (by decide) (Or.inl rfl) input
    ((first12.2.2.2 40).mpr (by decide)) ((price12 40).mpr le_rfl) n
theorem apply14 (input : Input 14 4098 23 2) (n : ℕ) : Extra n 14 ↔ n=29 :=
  classify (by decide) (by decide) (Or.inr rfl) input
    ((first14.2.2.2 300).mpr (by decide)) ((price14 300).mpr le_rfl) n

namespace Pivots
open Ten in
def clean10 (q : ℕ) := ∀ i : I, ∀ a : Fin 9, ∀ b : Fin 5, ∀ c : Fin 7,
  (codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ + codes i (a7 c).succ)%2^q≠0
open Twelve in
def clean12 (q : ℕ) := ∀ i : I, ∀ a : Fin 9, ∀ b : Fin 5, ∀ c : Fin 7, ∀ d : Fin 11,
  (codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ +
    codes i (a7 c).succ + codes i (a11 d).succ)%2^q≠0
def clean14 (q : ℕ) := ∀ i a b c d e, Fourteen.pivotValue i a b c d e %2^q ≠ 0

open Ten in
theorem ten (q : ℕ) : clean10 q ↔ 15≤q := by
  constructor
  · intro ok
    by_contra! lo
    apply ok 4 3 1 0
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : q≤14)) (by decide +kernel)
  · intro hi i a b c bad
    exact all_pivots i a b c (Nat.mod_eq_zero_of_dvd
      (dvd_trans (Nat.pow_dvd_pow 2 hi) (Nat.dvd_of_mod_eq_zero bad)))

open Twelve in
theorem twelve (q : ℕ) : clean12 q ↔ 20≤q := by
  constructor
  · intro ok
    by_contra! lo
    apply ok 6 7 0 4 3
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : q≤19)) (by decide +kernel)
  · intro hi i a b c d bad
    exact all_pivots i a b c d (Nat.mod_eq_zero_of_dvd
      (dvd_trans (Nat.pow_dvd_pow 2 hi) (Nat.dvd_of_mod_eq_zero bad)))

end Pivots
end Heights

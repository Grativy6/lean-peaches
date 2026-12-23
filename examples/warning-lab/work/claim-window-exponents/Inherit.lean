import TenFactors
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- Actual rows with the required modular readings and no equality, as late as requested. -/
def FalseLead (m b n : ℕ) :=
  33<n ∧ 2^b<ways n 16 ∧ ¬Extra n 16 ∧
  ∀ q : ℕ, q.Prime → 16<q → 2^m ≡ 1 [MOD q] → ways n 16 ≡ 2^b [MOD q]

theorem add_offset (h : original (b%m)) (dv : 2^m-1∣t) :
    ∀ q : ℕ, q.Prime → 16<q → 2^m ≡ 1 [MOD q] →
      ways (seed (b%m)+t) 16 ≡ 2^b [MOD q] := by
  intro q hp hi loop
  have d : q∣2^m-1 := (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp loop.symm
  have e : seed (b%m)+t ≡ seed (b%m) [MOD q] :=
    Nat.add_modEq_left_iff.mpr (d.trans dv)
  have useRow := row_digit hp e hi
  rw [small_power h] at useRow
  exact useRow.trans (shift loop _).symm

def rival (m b L : ℕ) :=
  seed (b%m) + (2^m-1)*(seed (b%m)+32*(L+2^b+35))

theorem bad_row (pos : 5≤m) (h : original (b%m)) (L : ℕ) :
    L<rival m b L ∧ FalseLead m b (rival m b L) := by
  let x := seed (b%m)
  let K := L+2^b+35
  let t := (2^m-1)*(x+32*K)
  let n := x+t
  have room : K≤t :=
    le_trans (by omega : K≤x+32*K)
      (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : m≠0) (by decide))))
  have large : L+2^b+35≤n := room.trans (Nat.le_add_left ..)
  have big : 2^b<n ∧ 33<n ∧ L<n := by
    have w := Nat.two_pow_pos b
    omega
  have low : n%32=0 := by
    have dv : 32∣(2:ℕ)^m := Nat.pow_dvd_pow 2 pos
    have e : n=x*2^m+32*((2^m-1)*K) := by
      unfold n t
      rw [mul_add,mul_left_comm (2^m-1) 32,←add_assoc,mul_comm (2^m-1) x,
        Nat.mul_sub_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right x (Nat.two_pow_pos m))]
    rw [e]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (dv.trans (dvd_mul_left ..)) (dvd_mul_right ..))
  have step : ways n 1≤ways n 16 := by
    rw [Window.Center.standard_count,Window.Center.standard_count]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by decide)) fun _ _ _ => Nat.zero_le _
  rw [one_count] at step
  have no : ¬ Extra n 16 := by
    intro paid
    have div := halfway_divides _ _ paid
    have small : n%16=0%16 := by omega
    have odd : ways n 16%2=1 :=
      (Window.Warning.Lift.compare 4 1 n 0 small).mpr low
    have zero := Nat.mod_eq_zero_of_dvd
      ((by decide : (2:ℕ)∣2^(2*16)).trans div)
    omega
  exact ⟨big.2.2,big.2.1,big.1.trans_le ((Nat.le_succ _).trans step),no,
    add_offset h (dvd_mul_right (2^m-1) (x+32*K))⟩

theorem late_screen (good : Tight m) (pos : 32<m) :
    (∀ L, ∃ n>L, FalseLead m b n) ↔ original (b%m) := by
  constructor
  · intro f
    obtain ⟨n,_,_,_,_,pass⟩ := f 33
    exact good b ⟨n,pass⟩
  exact fun h L => ⟨_,bad_row (by omega) h L⟩

end Window.Exponents

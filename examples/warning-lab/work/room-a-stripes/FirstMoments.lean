import MomentJet

noncomputable section
namespace Stripes.Moments
open Finset

variable {k a d n i : ℕ}

theorem atom_one (old : a ≤ n) (mem : i ∈ outside a n) (k d : ℕ) :
    atQ (term k a d n i) 1 = atQ (rest a d n) 0 * atom a d k i 1 := by
  have nz : (a:ℚ)-i ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp mem).1.symm)
  rw [term_first old mem k d 0,rest_zero mem,atom,mul_one,pow_one]
  field_simp

theorem atom_two (old : a ≤ n) (mem : i ∈ outside a n) (k d : ℕ) :
    atQ (term k a d n i) 2 =
      atQ (rest a d n) 1*atom a d k i 1 - atQ (rest a d n) 0*atom a d k i 2 := by
  have nz : (a:ℚ)-i ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp mem).1.symm)
  rw [term_first old mem k d 1,rest_zero mem,rest_next mem d 0,atom,atom,mul_one,pow_one,pow_mul]
  field_simp
  ring

theorem atom_three (old : a ≤ n) (mem : i ∈ outside a n) (k d : ℕ) :
    atQ (term k a d n i) 3 =
      atQ (rest a d n) 2*atom a d k i 1 - atQ (rest a d n) 1*atom a d k i 2 +
      atQ (rest a d n) 0*atom a d k i 3 := by
  have nz : (a:ℚ)-i ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp mem).1.symm)
  rw [term_first old mem k d 2,rest_zero mem,rest_next mem d 1,rest_next mem d 0]
  simp only [atom,pow_mul,pow_one]
  field_simp
  ring

theorem at_one (old : a ≤ n) (k d : ℕ) :
    atQ (onDisk a d (segment k n)) 1 =
      atQ (rest a d n) 1*(w k a:ℚ)+atQ (rest a d n) 0*part k a d n 1 := by
  rw [coefficients old,part,mul_sum]
  exact congrArg (_+·) (sum_congr rfl fun i hi => atom_one old hi k d)

theorem at_two (old : a ≤ n) (k d : ℕ) :
    atQ (onDisk a d (segment k n)) 2 =
      atQ (rest a d n) 2*(w k a:ℚ)+(atQ (rest a d n) 1*part k a d n 1 -
        atQ (rest a d n) 0*part k a d n 2) := by
  rw [coefficients old,part,part,mul_sum,mul_sum,← sum_sub_distrib]
  exact congrArg (_+·) (sum_congr rfl fun i hi => atom_two old hi k d)

theorem at_three (old : a ≤ n) (k d : ℕ) :
    atQ (onDisk a d (segment k n)) 3 =
      atQ (rest a d n) 3*(w k a:ℚ)+(atQ (rest a d n) 2*part k a d n 1 -
        atQ (rest a d n) 1*part k a d n 2 + atQ (rest a d n) 0*part k a d n 3) := by
  rw [coefficients old,part,part,part,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact congrArg (_+·) (sum_congr rfl fun i hi => atom_three old hi k d)

end Stripes.Moments

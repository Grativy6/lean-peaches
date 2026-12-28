import DialTable
import SevenSeed
open Stripes Seven

namespace Tenth
variable {l u j : ℤ}

theorem factor (ok : l^2*1024 ∣ charge l u) :
    l ∣ 15+449*u^2 ∧ l^2 ∣ numerator l u := by
  obtain ⟨v,eq⟩ := dvd_trans (dvd_mul_right (l^2) 1024) ok
  unfold charge at eq
  have first : l ∣ 15+449*u^2 := by
    refine ⟨l*v-u*(2684+35126*u^2)-l*quartic l u,?_⟩
    linear_combination eq
  refine ⟨first,?_⟩
  obtain ⟨z,ez⟩ := first
  refine ⟨449*v-35126*u*z-449*quartic l u,?_⟩
  unfold numerator
  linear_combination 449*eq-35126*l*u*ez

theorem value (low : 65536 ∣ l) (large : 65536 ≤ l)
    (ok : l^2*1024 ∣ charge l u) (eq : numerator l u=l^2*j) :
    j ≡ 79 [ZMOD 1024] := by
  have raw := dvd_mul_of_dvd_right ok (449^2)
  have turn : 449^2*charge l u =
      l^2*((449+35126*l*u)*j+449^2*quartic l u-678226*35126*u^2) := by
    unfold charge
    unfold numerator at eq
    linear_combination (449+35126*l*u)*eq
  have pos : 0 < l := by omega
  rw [turn,mul_dvd_mul_iff_left (by positivity : l^2≠0)] at raw
  have zero := Int.modEq_zero_iff_dvd.mpr low
  have sq := offset_residue low (factor ok).1
  have fourth := quartic_residue low sq
  have reduce : (449+35126*l*u)*j+449^2*quartic l u-678226*35126*u^2 ≡
      (449+35126*0*u)*j+449^2*35709-678226*35126*10801 [ZMOD 65536] := by gcongr
  have red := (Int.ModEq.of_dvd (by decide : (1024:ℤ) ∣ 65536) reduce.symm).trans
    (Int.modEq_zero_iff_dvd.mpr raw)
  simp only [mul_zero,zero_mul,add_zero] at red
  have pay := Int.modEq_zero_iff_dvd.mp red
  rw [Int.modEq_iff_dvd]
  omega

theorem no_charge {n u : ℕ} (start : 16 ≤ n)
    (pos : 0 < u) (short : 15*u < 2^n) :
    ¬ (2^n:ℤ)^2*1024 ∣ charge (2^n) u := by
  intro ok
  have low : (65536:ℤ) ∣ 2^n := pow_dvd_pow 2 start
  have large : (65536:ℤ) ≤ 2^n := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) start
  obtain ⟨j,eq⟩ := (factor ok).2
  obtain ⟨live,small⟩ := quotient_bounds large (by exact_mod_cast pos : (0:ℤ) < u)
    (by exact_mod_cast short) eq
  have last : j.toNat % 1024 = 79 := by
    have v := value low large ok eq
    unfold Int.ModEq at v
    omega
  apply ten (n:=n) (u:=u) (j:=j.toNat) (by omega) last
  have exact_pay : base (2^n) u=(2^n)^2*j.toNat := by
    have eq' : 201601*(u:ℤ)^2+678226*2^n*(u:ℤ)+6735 =
        (2^n:ℤ)^2*(j.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg live.le]
      unfold numerator at eq
      linear_combination eq
    unfold base
    exact_mod_cast eq'
  unfold agrees
  rw [exact_pay]

end Tenth

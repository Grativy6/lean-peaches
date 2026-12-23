import Consecutive
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem all_rows (k j t : ℕ) :
    Nat.lcmUpto k * ways (j+t) k ≡ Nat.lcmUpto k * ways j k [MOD t] := by
  induction j generalizing k with
  | zero =>
    have f := Window.Inside.raw_row t k
    have lo : 1≤ways t k := Window.K.positive t k
    rw [Nat.mul_sub_one] at f
    rw [zero_add,show ways 0 k=1 from rfl,mul_one]
    exact ((Nat.modEq_iff_dvd' (by simpa using Nat.mul_le_mul_left (Nat.lcmUpto k) lo)).mpr f).symm
  | succ j ih =>
    cases k with
    | zero => rw [zero_limit,zero_limit]
    | succ k =>
      have le : Nat.lcmUpto k∣Nat.lcmUpto (k+1) := by
        apply Finset.lcm_dvd
        intro i hi
        apply Finset.dvd_lcm (s:=Icc 1 (k+1)) (f:=id) (b:=i)
        have z := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨z.1,by omega⟩
      obtain ⟨w,h⟩ := le
      have lower := (ih k).mul_left w
      rw [←mul_assoc,←mul_assoc,mul_comm w,h.symm] at lower
      have upper := ih (k+1)
      rw [Nat.succ_add,ways,ways,mul_add,mul_add]
      exact upper.add lower

theorem displaced (kj : j≤k) (le : j≤n) (jb : j≤b) (e : ways n k=2^b) :
    n-j ∣ Nat.lcmUpto k * 2^j * (2^(b-j)-1) := by
  have step := all_rows k j (n-j)
  rw [Nat.add_sub_of_le le,e,saturated _ _ kj] at step
  have up := Nat.pow_le_pow_right (by decide : 0<2) jb
  have div := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left (Nat.lcmUpto k) up)).mp step.symm
  rwa [Nat.mul_sub,mul_one,mul_assoc,←pow_add,Nat.add_sub_of_le jb]

theorem shifted16 (small : j≤16) (le : 16<n) (jb : j≤b) (hit : ways n 16=2^b) :
    n-j ∣ 6435 * ((7 * (2^(b-j)-1)) * 2^(j+4)) := by
  have d := displaced small (by omega) jb hit
  rw [Window.Inside.constants.1] at d
  convert d using 1
  rw [pow_add]
  ring

theorem neighbor16 (hit : ways n 16=2^b) :
    n+1 ∣ 6435 * ((7 * (2^b-1)) * 2^4) := by
  have h := (neighbors (m:=8) hit).2
  change n+1 ∣ fee 16*(2^b-1) at h
  rw [Window.Inside.constants.2] at h
  exact h.trans ⟨429,by ring⟩

end Window.Signs

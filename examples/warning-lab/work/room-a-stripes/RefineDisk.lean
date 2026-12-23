import LinearDisk
import StackLoss

noncomputable section
namespace Stripes.Tree
open Polynomial

theorem coeff_layer {P : ℤ[X]} {v m : ℕ}
    (all : ∀ i, (2:ℤ)^v ∣ P.coeff i)
    (top : ¬(2:ℤ)^(v+1) ∣ P.coeff m)
    (high : ∀ i, m < i → (2:ℤ)^(v+1) ∣ P.coeff i) : Layer P v m := by
  obtain ⟨f,h⟩ := (C_dvd_iff_dvd_coeff _ _).mpr all
  have ok (i : ℕ) : (f.map red).coeff i = 0 ↔ (2:ℤ)^(v+1) ∣ P.coeff i := by
    rw [h,coeff_C_mul,coeff_map,red_zero,pow_succ,
        mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)]
  have nz : (f.map red).coeff m ≠ 0 := mt (ok m).mp top
  refine ⟨f,h,fun bad => nz (by rw [bad,coeff_zero]),?_⟩
  exact natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => (ok i).mpr (high i hi))) nz

theorem narrow_coeff (P : ℤ[X]) (a h i : ℕ) :
    (2:ℤ)^(h*i) ∣ (onDisk a h P).coeff i := by
  rw [onDisk_coeff,← pow_mul]
  exact dvd_mul_left _ _

theorem constant (P : ℤ[X]) (a h : ℕ) : (onDisk a h P).coeff 0 = P.eval (a:ℤ) := by
  rw [onDisk_coeff,taylor_coeff_zero,pow_zero,mul_one]

theorem Affine.on_path {P : ℤ[X]} (p : Affine P) {a h : ℕ} (pos : 0 < h)
    (dv : (2:ℤ)^h ∣ P.eval (a:ℤ)) : Layer (onDisk a h P) h 1 := by
  apply coeff_layer
  · intro i
    by_cases z : i=0
    · rwa [z,constant]
    · have le := Nat.mul_le_mul_left h (show 1 ≤ i by omega)
      rw [mul_one] at le
      exact dvd_trans (pow_dvd_pow _ le) (narrow_coeff _ _ _ _)
  · rw [onDisk_coeff,taylor_coeff_one,pow_one,mul_comm,pow_succ,
        mul_dvd_mul_iff_left (by simp : (2:ℤ)^h ≠ 0)]
    exact p.slope _
  · intro i hi
    have le := Nat.mul_le_mul_left h (show 2 ≤ i from hi)
    rw [mul_two] at le
    exact dvd_trans (pow_dvd_pow _ (by omega : h+1 ≤ h*i)) (narrow_coeff _ _ _ _)

theorem off_path {P : ℤ[X]} {a h : ℕ} (bad : ¬(2:ℤ)^h ∣ P.eval (a:ℤ)) :
    ∃ u ≤ h, Layer (onDisk a h P) u 0 := by
  obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show P.eval (a:ℤ) ≠ 0 by
    intro eq;exact bad (by simp [eq]))
  have lt : u < h := by
    by_contra! le
    exact bad (dvd_trans (pow_dvd_pow _ le) ord.lower)
  have above (i : ℕ) (hi : 0 < i) : (2:ℤ)^(u+1) ∣ (onDisk a h P).coeff i := by
    have le := Nat.mul_le_mul_left h (show 1 ≤ i from hi)
    rw [mul_one] at le
    exact dvd_trans (pow_dvd_pow _ (le_trans lt le))
      (narrow_coeff _ _ _ _)
  refine ⟨u,lt.le,coeff_layer ?_ (by rw [constant];exact ord.upper) above⟩
  intro i
  cases i with
  | zero => rw [constant];exact ord.lower
  | succ i => exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (above _ (Nat.succ_pos i))

/-- If the linear reduction has a certified root word x, that
    subdisk keeps degree one and every other word gets degree zero. -/
theorem linear_refine {P : ℤ[X]} {v h x : ℕ} (p : Layer P v 1)
    (word : x < 2^h) (hit : (2:ℤ)^(v+h) ∣ P.eval (x:ℤ))
    {y : ℕ} (lt : y < 2^h) :
    ∃ u ≤ v+h, Layer (onDisk y h P) u (if y=x then 1 else 0) := by
  by_cases z : h=0
  · subst h
    rw [pow_zero] at word lt
    have ey : y=0 := by omega
    have ex : x=0 := by omega
    exact ⟨v,by omega,by simpa [onDisk,ey,ex] using p⟩
  obtain ⟨f,eq,nz,deg⟩ := p
  have af := affine_of_degree nz deg
  rw [eq,eval_mul,eval_C,pow_add,mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)] at hit
  rw [eq,disk_mul,show onDisk y h (C ((2:ℤ)^v)) = C ((2:ℤ)^v) by simp [onDisk]]
  have scale := Lift.scalar (OrderTwo.pow v)
  by_cases same : y=x
  · subst y
    exact ⟨_,le_rfl,by simpa using scale.mul (af.on_path (by omega) hit)⟩
  have bad : ¬ (2:ℤ)^h ∣ f.eval (y:ℤ) := by
    intro dv
    have d := af.reflects (dvd_sub hit dv)
    have eqv : y ≡ x [MOD 2^h] := Nat.modEq_iff_dvd.mpr (by simpa only
      [Nat.cast_pow,Nat.cast_ofNat] using d)
    exact same (eqv.eq_of_lt_of_lt lt word)
  obtain ⟨n,le,layer⟩ := off_path bad
  exact ⟨v+n,by omega,by simpa [same] using scale.mul layer⟩

end Stripes.Tree

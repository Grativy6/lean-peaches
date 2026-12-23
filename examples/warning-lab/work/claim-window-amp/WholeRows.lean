import ExactPrice
namespace Window.Amp
open Finset

theorem includes (k n : ℕ) : L k∣common k n 0 := by
  unfold L
  apply Finset.lcm_dvd
  intro j a
  have u := mem_Icc.mp a
  have t := (across_rule n k (common k n 0)).mp (dvd_refl _) (n%j)
    ((Nat.mod_lt _ u.1).le.trans u.2)
  exact dvd_trans (Nat.dvd_sub_mod _) t

theorem full_mass {k n : ℕ} (lo : k<n) :
    common k n 0=mass n k*ratio k n := by
  rw [←exact_ratio lo,spacing,Nat.gcd_eq_right_iff_dvd.mpr (includes k n),
    Nat.mul_div_cancel' (includes k n)]

theorem sub_mass {n k j : ℕ} (lo : k<n) (le : j≤k) :
    n.choose j*mass (n-j) (k-j) = mass n k*k.choose j := by
  rw [mass,mass,show n-j-(k-j)=n-k by omega,mul_assoc (n-k),Nat.choose_mul le,mul_left_comm]

theorem endpoint (k n : ℕ) (lo : k<n) : n∣mass n k := by
  have h := Nat.add_one_mul_choose_eq (n-1) k
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at h
  exact ⟨_,(mass_right _ _).trans h.symm⟩

-- One integer multiplier suffices for all corresponding columns.
-- Every other working multiplier must be a multiple of it.
theorem column_ratio {k n : ℕ} (lo : k<n) (x : ℕ) :
    ratio k n ∣ x ↔ ∀ j≤k, k.choose j ∣ n.choose j*x := by
  have p : 0<mass n k :=
    Nat.mul_pos (by omega : 0<n-k) (Nat.choose_pos lo.le)
  rw [←Nat.mul_dvd_mul_iff_left p,←full_mass lo,common,Nat.add_zero,Nat.add_zero,across_rule]
  have t (j : ℕ) (l : j≤k) :
      k.choose j ∣ n.choose j*x ↔ mass (n-j) (k-j) ∣ mass n k*x := by
    rw [←Nat.mul_dvd_mul_iff_left p,←sub_mass lo l,mul_left_comm (mass n k),
      Nat.mul_dvd_mul_iff_left (Nat.choose_pos (l.trans lo.le))]
  constructor
  · intro a j l
    apply (t j l).mpr
    apply common_mass _ _ _ (by omega)
    intro i b
    rw [Nat.sub_sub]
    exact a _ (by omega)
  · exact fun h j l => dvd_trans (endpoint _ _ (by omega)) ((t j l).mp (h j l))

theorem unit_iff {k n : ℕ} (lo : k<n) :
    ratio k n=1 ↔ ∀ j≤k, k.choose j ∣ n.choose j := by
  simpa using column_ratio lo 1

theorem first_column {k n : ℕ} (lo : k<n) (hk : 0<k) : k∣n*ratio k n := by
  simpa using (column_ratio lo _).mp (dvd_refl _) 1 hk

theorem rare {k n : ℕ} (hk : 0<k) (far : 3*k<n) (high : k*L k≤2*(n-k)*gap k n)
    (lack : ¬Fixed k n 0) :
    ratio k n=1 ∧ k∣n ∧ ∀ j≤k, k.choose j∣n.choose j := by
  have low := ratio_pos (by omega : k<n)
  have unit : ratio k n=1 := by
    by_contra ne
    apply lack
    rw [fixed_price hk far,sizeUnit]
    exact high.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have d := first_column (by omega : k<n) hk
  rw [unit,mul_one] at d
  exact ⟨unit,d,(unit_iff (by omega)).mp unit⟩

end Window.Amp

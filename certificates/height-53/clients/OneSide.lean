import clients.TentArea

/-! One side can be chosen separately at each successful cutoff.
The cutoff on the left of the inequality lies inside the paid half. -/
noncomputable section
namespace CleanPeaches.OneSide
open Finset MeasureTheory Filter MeanTest Tent

def side (v : ℤ) (N : ℕ) : ℕ := ∑ n ∈ Ioc 0 N, (v * walk n).toNat
def cheap (N : ℕ) := min (side 1 N) (side (-1) N)

theorem scale_sign {v : ℤ} (unit : |v| = 1) : |(v:ℝ)| = 1 := by exact_mod_cast unit

theorem cell_sum (g : ℝ → ℝ) (atZero : g 0 = 0)
    (int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun x ↦ g (M x)) volume a b)
    (N : ℕ) :
    (∫ x in (0:ℝ)..((N:ℝ)+1), g (M x)) = ∑ n ∈ Ioc 0 N, g (walk n) := by
  have join := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun n : ℕ ↦ (n:ℝ)) (n:=N+1)
    (fun j _ ↦ int _ _ (Nat.cast_nonneg j) (by simp))
  have eq (n : ℕ) : (∫ x in (n:ℝ)..((n+1:ℕ):ℝ), g (M x)) = g (walk n) := by
    rw [Nat.cast_add_one]
    have const : (∫ _ in (n:ℝ)..(n:ℝ)+1, g (walk n)) = g (walk n) := by
      rw [intervalIntegral.integral_const,add_sub_cancel_left,one_smul]
    refine Eq.trans ?_ const
    rw [intervalIntegral.integral_of_le (by simp), intervalIntegral.integral_of_le (by simp),
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    change g (M x) = g (walk n)
    rw [M,Nat.floor_eq_on_Ico n x hx,walk_cast]
  simp only [eq,Nat.cast_zero] at join
  rw [Nat.cast_add_one] at join
  rw [← join,Nat.range_eq_Icc_zero_sub_one _ (by omega),Nat.add_sub_cancel,
    Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons]
  have z : walk 0 = 0 := by simp [walk]
  rw [z,Int.cast_zero,atZero,zero_add]

theorem area_integral (N : ℕ) :
    (∫ x in (0:ℝ)..((N:ℝ)+1), |M x|) = (area N:ℝ) := by
  rw [cell_sum (fun z : ℝ ↦ |z|) (abs_zero) (fun _ _ nn le ↦ (int_M nn le).abs) N]
  rw [area,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← Int.cast_natCast (R:=ℝ), Int.natCast_natAbs, Int.cast_abs]

theorem payment {v : ℤ} (unit : |v| = 1) (N : ℕ) :
    (∫ x in (0:ℝ)..((N:ℝ)+1), |M x| + (v:ℝ)*M x) = 2 * (side v N:ℝ) := by
  have int (a b : ℝ) (nn : 0 ≤ a) (le : a ≤ b) :=
    (int_M nn le).abs.add ((int_M nn le).const_mul (v:ℝ))
  rw [cell_sum (fun z : ℝ ↦ |z|+(v:ℝ)*z) (by simp) int N]
  rw [side,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Int.cast_natCast (R:=ℝ), Int.toNat_eq_max, Int.cast_max, Int.cast_mul, Int.cast_zero]
  have eq : |(v:ℝ) * walk i| = |(walk i:ℝ)| := by rw [abs_mul,scale_sign unit,one_mul]
  rw [← eq]
  rcases le_total 0 ((v:ℝ)*walk i) with h|h
  · rw [abs_of_nonneg h,max_eq_left h];ring
  · rw [abs_of_nonpos h,max_eq_right h];ring

theorem inner {H N : ℕ} (half : 2*(H+1) ≤ N) :
    ((N:ℝ)/4) * area H ≤ ∫ x in (0:ℝ)..(N:ℝ), paired N x * |M x| := by
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have hi : (H:ℝ)+1 ≤ (N:ℝ)/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by rw [mul_comm]; exact_mod_cast half)
  have hp : 0 ≤ (H:ℝ)+1 := by positivity
  have ok (x : ℝ) : 0 ≤ paired N x * |M x| := by
    rcases lt_or_ge x 1 with h|h
    · simp [zero_below h]
    · exact mul_nonneg (paired_bounds h N).1 (abs_nonneg _)
  rw [← area_integral, ← intervalIntegral.integral_const_mul]
  have mul (b : ℝ) (p : 0 ≤ b) :=
    (int_M le_rfl p).abs.continuousOn_mul (continuous_paired N).continuousOn
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hp
    (hi.trans (half_le_self nn)) (.of_forall ok) (mul N nn))
  apply intervalIntegral.integral_mono_on hp ((int_M le_rfl hp).abs.const_mul _) (mul _ hp)
  intro x hx
  rcases lt_or_ge x 1 with h|h
  · simp [zero_below h]
  · exact mul_le_mul_of_nonneg_right (paid h (hx.2.trans hi)) (abs_nonneg _)

theorem outer {v : ℤ} (unit : |v| = 1) (N : ℕ) :
    (∫ x in (0:ℝ)..(N:ℝ), paired N x * |M x|) ≤
      3*(N:ℝ)*side v N + 3*(N:ℝ)^2 := by
  let g (x : ℝ) := |M x| + (v:ℝ)*M x
  have nn (x : ℝ) : 0 ≤ g x := by
    have lower := neg_le_abs ((v:ℝ)*M x)
    rw [abs_mul,scale_sign unit,one_mul] at lower
    unfold g
    linarith only [lower]
  have pos := Nat.cast_nonneg (α:=ℝ) N
  have int (b : ℝ) (p : 0 ≤ b) : IntervalIntegrable g volume 0 b :=
    (int_M le_rfl p).abs.add ((int_M le_rfl p).const_mul _)
  have signCap : (∫ x in (0:ℝ)..(N:ℝ), g x) ≤ 2 * side v N := by
    rw [← payment unit]
    exact intervalIntegral.integral_mono_interval le_rfl pos (by simp) (.of_forall nn)
      (int _ (by positivity))
  have wm := (int_M le_rfl pos).continuousOn_mul (continuous_paired N).continuousOn
  have wa := (int_M le_rfl pos).abs.continuousOn_mul (continuous_paired N).continuousOn
  have cmp :
      (∫ x in (0:ℝ)..(N:ℝ), paired N x * |M x|) ≤
      ∫ x in (0:ℝ)..(N:ℝ), (3*(N:ℝ)/2)*g x - (v:ℝ)*(paired N x*M x) := by
    apply intervalIntegral.integral_mono_on pos wa (((int _ pos).const_mul _).sub (wm.const_mul _))
    intro x _
    rcases lt_or_ge x 1 with low|high
    · simp [g,zero_below low]
    · have h := mul_le_mul_of_nonneg_right (paired_bounds high N).2 (nn x)
      unfold g at h ⊢
      linarith only [h]
  rw [intervalIntegral.integral_sub ((int _ pos).const_mul _) (wm.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at cmp
  have signed := neg_le_abs ((v:ℝ) * ∫ x in (0:ℝ)..(N:ℝ), paired N x*M x)
  rw [abs_mul,scale_sign unit,one_mul] at signed
  linarith only [cmp,signed,paired_charge N,
    mul_le_mul_of_nonneg_left signCap pos]

theorem transfer {H N : ℕ} (half : 2*(H+1) ≤ N) {v : ℤ} (unit : |v| = 1) :
    area H ≤ 12*side v N + 12*N := by
  have h := (inner half).trans (outer unit N)
  have p : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have bound : (area H:ℝ) ≤ 12*side v N + 12*N := by
    apply le_of_mul_le_mul_left _ p
    linarith only [h]
  exact_mod_cast bound

theorem cheaper {H N : ℕ} (half : 2*(H+1) ≤ N) :
    area H ≤ 12*cheap N + 12*N := by
  unfold cheap
  rcases le_total (side 1 N) (side (-1) N) with h|h
  · rw [min_eq_left h]
    exact transfer half (by decide)
  · rw [min_eq_right h]
    exact transfer half (by decide)

theorem price {N C : ℕ} (large : 4 ≤ N) (paid : cheap N ^ 2 ≤ C*N^3) :
    let H := N/2-1
    area H ^ 2 ≤ (288*125*(C+1))*H^3 := by
  intro H
  have half : 2*(H+1) ≤ N := by unfold H;omega
  have size : N ≤ 5*H := by unfold H;omega
  have upper := Nat.pow_le_pow_left (cheaper half) 2
  calc
    _ ≤ (12*cheap N+12*N)^2 := upper
    _ ≤ 288*((cheap N)^2+N^2) := by nlinarith only [sq_nonneg ((cheap N:ℤ) - (N:ℤ))]
    _ ≤ 288*(C*N^3+N^3) := by
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add paid (Nat.pow_le_pow_right (by omega) (by decide))
    _ = 288*(C+1)*N^3 := by ring
    _ ≤ 288*(C+1)*(5*H)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3)
    _ = _ := by ring

/-- The cheaper side may switch from one successful cutoff to the next.
The statement has only one unbounded arithmetic hypothesis. -/
theorem rh_of_cheaper {C : ℕ}
    (pay : ∀ K : ℕ, ∃ N ≥ K, cheap N ^ 2 ≤ C*N^3) :
    _root_.RiemannHypothesis := by
  apply rh_of_area (C:=288*125*(C+1))
  intro K
  obtain ⟨N,late,paid⟩ := pay (2*K+4)
  exact ⟨N/2-1,by omega,price (by omega) paid⟩

end CleanPeaches.OneSide

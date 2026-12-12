import clients.PowerDifference
import clients.Pulse
import CleanPeaches.CellSeries

/-! The Mellin reading as a convergent series on the reciprocal cells,
valid strictly to the right of zero, including the critical line. The cell
partition follows CleanPeaches.CellSeries. -/
noncomputable section
namespace CleanPeaches.SignedAbel
open Complex MeasureTheory Set Filter Pulse PowerDifference
open scoped Topology

private theorem inside (i : ℕ) : reciprocalCell i ⊆ Ioc (0:ℝ) 1 := by
  apply Ioc_subset_Ioc <;> first | positivity | rw [div_le_one (by positivity)];simp

private theorem cover : (⋃ i, reciprocalCell i) = Ioc 0 1 := by
  refine Subset.antisymm (iUnion_subset inside) (fun x hx ↦ ?_)
  have pos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr ((one_le_inv₀ hx.1).mpr hx.2)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact mem_iUnion.mpr ⟨i,(mem_reciprocalCell_iff hx).mpr hi⟩

private theorem disjoint : Pairwise (Function.onFun Disjoint reciprocalCell) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x l r
  have a := (mem_reciprocalCell_iff (inside _ l)).mp l
  have b := (mem_reciprocalCell_iff (inside _ r)).mp r
  omega

private theorem one_cell {s : ℂ} (p : 0 < s.re) (i : ℕ) :
    s * (∫ x in reciprocalCell i, wave s x) = jump s ((i:ℝ)+1) := by
  have e : 1/((i:ℝ)+2) ≤ 1/((i:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have inv (x : ℝ) (pos : 0 < x) : ((1/x:ℝ):ℂ)^s = fall s x := by
    rw [one_div,ofReal_inv,Complex.inv_cpow _ _ (by
      rw [arg_ofReal_of_nonneg pos.le]; exact Real.pi_pos.ne),fall,Complex.cpow_neg]
  rw [reciprocalCell,← intervalIntegral.integral_of_le e,wave_integral p,inv _ (by positivity),
    inv _ (by positivity),mul_div_cancel₀ _ (ne_zero_of_re_pos p),jump]
  rw [show (i:ℝ)+1+1 = i+2 by ring]

theorem measured {s : ℂ} (p : 0 < s.re) (f : ℕ → ℂ)
    (int : IntegrableOn (fun x ↦ wave s x * f ⌊x⁻¹⌋₊) (Ioc (0:ℝ) 1) volume) :
    HasSum (fun i : ℕ ↦ f (i+1) * jump s ((i:ℝ)+1))
      (s * ∫ x in Ioc (0:ℝ) 1, wave s x * f ⌊x⁻¹⌋₊) := by
  have h := hasSum_integral_iUnion (s:=reciprocalCell) (fun _ ↦ measurableSet_Ioc)
    disjoint (by rwa [cover] : IntegrableOn (fun x ↦ wave s x * f ⌊x⁻¹⌋₊)
      (⋃ i,reciprocalCell i) volume)
  rw [cover] at h
  apply (h.mul_left s).congr_fun
  intro i
  have e : (∫ x in reciprocalCell i, wave s x * f ⌊x⁻¹⌋₊) =
      ∫ x in reciprocalCell i, wave s x * f (i+1) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [(mem_reciprocalCell_iff (inside i hx)).mp hx]
  rw [e,integral_mul_const,← one_cell p i]
  ring

theorem wave_int {s : ℂ} (p : 0 < s.re) :
    IntegrableOn (wave s) (Ioc (0:ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' (by rw [sub_re,one_re]; linarith))

theorem constant {s : ℂ} (p : 0 < s.re) :
    HasSum (fun i : ℕ ↦ jump s ((i:ℝ)+1)) 1 := by
  have h := measured p (fun _ ↦ 1) (by simpa using wave_int p)
  simp only [one_mul,mul_one] at h
  rw [← intervalIntegral.integral_of_le zero_le_one,wave_integral p,ofReal_zero,ofReal_one,
    Complex.zero_cpow (ne_zero_of_re_pos p),one_cpow,sub_zero,
    mul_div_cancel₀ _ (ne_zero_of_re_pos p)] at h
  exact h

theorem column {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {d : ℕ} (dp : 0 < d) :
    HasSum (fun i : ℕ ↦ (((i+1)%d : ℕ):ℂ)/d * jump s ((i:ℝ)+1)) 0 := by
  have int : IntegrableOn (fun x ↦ wave s x * sensor d x) (Ioc (0:ℝ) 1) volume := by
    apply Integrable.mono (wave_int p)
    · exact (show Measurable (fun x ↦ wave s x * sensor d x) by
        have hm := sensor_measurable d
        unfold wave
        fun_prop).aestronglyMeasurable
    · exact .of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (sensor_norm_le dp x)
  have h := measured p (fun k ↦ ((k%d:ℕ):ℂ)/d) int
  have m := mellin_sensor_identity p off dp
  rw [zero,mul_zero,mellin,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self) (by
      intro x hx
      have high : 1 < x := lt_of_not_ge fun le ↦ hx.2 ⟨hx.1,le⟩
      simp [sensor_of_one_lt high])] at m
  change s * (∫ x in Ioc (0:ℝ) 1, wave s x * sensor d x) = 0 at m
  rw [← m]
  exact h

theorem residual_sum (r : ResidueRow) {s : ℂ} (p : 0 < s.re)
    (off : s ≠ 1) (zero : riemannZeta s = 0) :
    HasSum (fun i : ℕ ↦ ((1-r.value (i+1):ℚ):ℂ)*jump s ((i:ℝ)+1)) 1 := by
  let vals (d : ↥r.support) (i : ℕ) :=
    (r.weight d : ℂ) * ((((i+1)%d.val:ℕ):ℂ)/d.val * jump s ((i:ℝ)+1))
  have single (d : ↥r.support) : HasSum (vals d) 0 := by
    simpa only [mul_zero] using (column p off zero (r.positive d.val d.property)).mul_left
      (r.weight d : ℂ)
  have rows := hasSum_sum (s:=Finset.univ) (f:=vals) (a:=fun _ ↦ (0:ℂ)) (fun d _ ↦ single d)
  have result := (constant p).sub rows
  rw [Finset.sum_const_zero,sub_zero] at result
  apply result.congr_fun
  intro i
  simp only [ResidueRow.value,rowSum,smul_eq_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,sub_mul,one_mul,Finset.sum_mul,vals,
    mul_assoc]

open Finset

def Prefix (r : ResidueRow) (P : ℕ → ℚ) := P 0 = 0 ∧
  ∀ k : ℕ, P (k+1) - P k = 1-r.value (k+1)

def weightedSum (s : ℂ) (P : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range n, (P (i+1):ℂ) * second s ((i:ℝ)+1)

theorem by_parts {r : ResidueRow} {P : ℕ → ℚ} (rule : Prefix r P) (s : ℂ) (n : ℕ) :
    weightedSum s P n =
      (∑ i ∈ range n, ((1-r.value (i+1):ℚ):ℂ)*jump s ((i:ℝ)+1)) -
        (P n:ℂ)*jump s ((n:ℝ)+1) := by
  induction n with
  | zero => simp [weightedSum,rule.1]
  | succ n ih =>
    unfold weightedSum at *
    rw [sum_range_succ,sum_range_succ,ih,← rule.2 n,Rat.cast_sub,second,Nat.cast_add_one]
    ring

theorem limit {r : ResidueRow} {P : ℕ → ℚ} (rule : Prefix r P) {B : ℝ}
    (cap : ∀ n, |(P n:ℝ)| ≤ B) {s : ℂ} (p : 0 < s.re)
    (off : s ≠ 1) (zero : riemannZeta s = 0) :
    Tendsto (weightedSum s P) atTop (𝓝 1) := by
  have top := residual_sum r p off zero
  have jumps : Tendsto (fun n : ℕ ↦ jump s ((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (tends p).sub ((tends p).comp (tendsto_add_atTop_nat 1))
    simpa only [jump,Function.comp_def,Nat.cast_add_one,sub_zero] using h
  have tail : Tendsto (fun n ↦ (P n:ℂ)*jump s ((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := jumps.norm.const_mul B
    rw [norm_zero,mul_zero] at h
    apply squeeze_zero_norm _ h
    intro n
    rw [norm_mul,norm_ratCast]
    exact mul_le_mul_of_nonneg_right (cap n) (norm_nonneg _)
  have h := top.tendsto_sum_nat.sub tail
  rw [sub_zero] at h
  exact h.congr (fun n ↦ (by_parts rule s n).symm)

def bill (P : ℕ → ℚ) (n : ℕ) : ℝ := ∑ i ∈ range n, |(P (i+1):ℝ)| * fee ((i:ℝ)+1)

theorem tail {P : ℕ → ℚ} {B L : ℝ} {T : ℕ}
    (cap : ∀ n, |(P n:ℝ)| ≤ B) (lp : 0 < L) (sq : L^2 ≤ T)
    (n : ℕ) (late : T ≤ n) :
    bill P n ≤ bill P T + (B/L)/((T:ℝ)+1) := by
  have nn := (abs_nonneg _).trans (cap 0)
  have monotone : bill P n + (B/L)/((n:ℝ)+1) ≤ bill P T + (B/L)/((T:ℝ)+1) := by
    induction n,late using Nat.le_induction with
    | base => exact le_rfl
    | succ k le ih =>
      have bound : L ≤ Real.sqrt ((k:ℝ)+1) :=
        (Real.le_sqrt lp.le (by positivity)).mpr (sq.trans ((Nat.cast_le.mpr le).trans
          (le_add_of_nonneg_right zero_le_one)))
      have step : |(P (k+1):ℝ)| * fee ((k:ℝ)+1) ≤
          (B/L)/((k:ℝ)+1) - (B/L)/(((k+1:ℕ):ℝ)+1) := by
        have cost := div_le_div₀ nn (cap (k+1)) lp bound
        have fact : |(P (k+1):ℝ)| * fee ((k:ℝ)+1) =
            (|(P (k+1):ℝ)| / Real.sqrt ((k:ℝ)+1)) / (((k:ℝ)+1)*(k+1+1)) := by
          unfold fee
          field_simp
        rw [fact]
        exact (div_le_div_of_nonneg_right cost (by positivity :
          0 ≤ ((k:ℝ)+1)*(k+1+1))).trans_eq (by push_cast; field_simp;ring)
      unfold bill at *
      rw [sum_range_succ]
      linarith only [step,ih]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (B/L)/((n:ℝ)+1))).trans monotone

theorem obstruction {r : ResidueRow} {P : ℕ → ℚ} (rule : Prefix r P) {B L : ℝ} {T : ℕ}
    (cap : ∀ n, |(P n:ℝ)| ≤ B) (lp : 0 < L) (sq : L^2 ≤ T)
    {s : ℂ} (p : 1/2 ≤ s.re) (off : s ≠ 1) (zero : riemannZeta s = 0) :
    1 ≤ ‖s‖ * ‖s+1‖ * (bill P T + (B/L)/((T:ℝ)+1)) := by
  have lim := (limit rule cap (by linarith : 0 < s.re) off zero).norm
  rw [norm_one] at lim
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop T] with n late
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail cap lp sq n late) (by positivity :
    0 ≤ ‖s‖ * ‖s+1‖))
  rw [bill,mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_mul,norm_ratCast]
  exact (mul_le_mul_of_nonneg_left (bound p (show (1:ℝ) ≤ i+1 by simp))
    (abs_nonneg (P (i+1):ℝ))).trans_eq (by ring)

end CleanPeaches.SignedAbel

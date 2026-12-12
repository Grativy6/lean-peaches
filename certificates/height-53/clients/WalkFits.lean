import clients.WalkPhase
import clients.HeightTen

/-! At each of two stretches the sampled planar walk can nearly
follow a different affine line. No common direction, offset, cutoff
or growth constant is required between stretches. -/
noncomputable section
namespace CleanPeaches.WalkScale
open Filter Complex Pulse

def Fit (b : ℕ) (β : ℝ) (allowed : ℝ → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, ∃ N ≥ K, ∃ x y c : ℝ, |x|+|y| = 1 ∧ allowed x y ∧
    scatter (row b x y) c (b*(2*N)) ≤ C*(N:ℝ)^β

def Free (b : ℕ) (β : ℝ) := Fit b β (fun _ _ ↦ True)

theorem excludes {s : ℂ} {β : ℝ} (beta : 0 ≤ β) (right : β < s.re) (small : s.re < 1)
    {b : ℕ} (bp : 0 < b) {allowed : ℝ → ℝ → Prop} (fit : Fit b β allowed)
    {g : ℝ} (gp : 0 < g)
    (seen : ∀ x y : ℝ, |x|+|y| = 1 → allowed x y → g ≤ ‖multiplier s b x y‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have p := beta.trans_lt right
  obtain ⟨C,cn,avail⟩ := fit
  let A := g * (‖difference s‖ * ‖mainTerm s‖)
  let B := 2*bias s
  let D := 3*factor s
  have ap : 0 < A := mul_pos gp (mul_pos (difference_pos p) (norm_pos_iff.mpr (main_ne small)))
  have bn : 0 ≤ B := by unfold B bias;positivity
  have dn : 0 ≤ D := by unfold D factor;positivity
  have grow := (tendsto_rpow_atTop (sub_pos.mpr right)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,late⟩ := eventually_atTop.mp (grow.eventually_gt_atTop ((B+D*C)/A))
  obtain ⟨N,large,x,y,c,unit,ok,price⟩ := avail (max K 2)
  have hn : 2 ≤ N := (le_max_right ..).trans large
  have gt : (B+D*C)/A < (N:ℝ)^(s.re-β) := late N ((le_max_left ..).trans large)
  have n : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (by omega)
  have np := zero_lt_one.trans_le n
  have cost : A * (N:ℝ)^s.re ≤ B + D*scatter (row b x y) c (b*(2*N)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (seen x y unit ok)
      (by positivity : 0 ≤ ‖difference s‖ * ‖mainTerm s‖)) (by positivity)).trans
        (offset p small hz bp hn unit c)
  have top := mul_lt_mul_of_pos_right ((div_lt_iff₀ ap).mp gt) (Real.rpow_pos_of_pos np β)
  rw [mul_right_comm _ A,← Real.rpow_add np,sub_add_cancel] at top
  linarith only [top,cost,mul_le_mul_of_nonneg_left price dn,
    mul_le_mul_of_nonneg_left (Real.one_le_rpow n beta) bn]

theorem free_excludes {s : ℂ} {β : ℝ} (beta : 0 ≤ β) (right : β < s.re) (small : s.re < 1)
    {b : ℕ} (bp : 0 < b) (fit : Free b β) (nz : ((b:ℂ)^s).im ≠ 0) :
    riemannZeta s ≠ 0 :=
  excludes beta right small bp fit (gap_positive nz) (fun _ _ h _ ↦ gap_le _ h)

theorem test {s : ℂ} (high : 1/2 < s.re) (off : s ≠ 1)
    {β : ℝ} (beta : 0 ≤ β) (right : β < s.re) (two : Free 2 β) (three : Free 3 β) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with small|big
  · by_cases h : s.im = 0
    · exact HeightTen.right_half high.le off (by simp [h])
    rcases separate h with h|h
    · exact free_excludes beta right small (by decide) two (by simpa using h)
    · exact free_excludes beta right small (by decide) three (by simpa using h)
  exact riemannZeta_ne_zero_of_one_le_re big

theorem rh_of_fits (two : Free 2 (1/2)) (three : Free 3 (1/2)) :
    _root_.RiemannHypothesis := by
  apply rh_of_right
  exact fun _ high off ↦ test high off (by norm_num) high two three

theorem rh_of_flexible (fits : ∀ β : ℝ, 1/2 < β → Free 2 β ∧ Free 3 β) :
    _root_.RiemannHypothesis := by
  apply rh_of_right
  intro s high off
  obtain ⟨β,p,r⟩ := exists_between high
  exact test high off (by linarith) r (fits β p).1 (fits β p).2

def Fixed (b : ℕ) (β : ℝ) := Fit b β (fun x y ↦ x = 2/3 ∧ y = -1/3)

theorem fixed_excludes {β : ℝ} (nn : 0 ≤ β) (fit : Fixed 2 β) {s : ℂ}
    (high : β < s.re) : riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with small|big
  · have norm : ‖(2:ℂ)^s‖ < 2 := by
      have pr := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) small
      rw [Real.rpow_one] at pr
      simpa using (norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) s).trans_lt pr
    have nz : multiplier s 2 (2/3) (-1/3) ≠ 0 := by
      intro z
      unfold multiplier at z
      push_cast at z
      have e : (2:ℂ)^s = 2 := by linear_combination -3*z
      rw [e,Complex.norm_ofNat] at norm
      exact lt_irrefl _ norm
    apply excludes nn high small (by decide) fit (norm_pos_iff.mpr nz)
    rintro _ _ _ ⟨rfl,rfl⟩
    exact le_rfl
  exact riemannZeta_ne_zero_of_one_le_re big

theorem rh_of_signed (fit : Fixed 2 (1/2)) : _root_.RiemannHypothesis :=
  rh_of_right fun _ high _ ↦ fixed_excludes (by norm_num) fit high

end CleanPeaches.WalkScale

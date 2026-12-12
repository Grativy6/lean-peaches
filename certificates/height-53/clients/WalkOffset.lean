import clients.WalkMix

/-! The same choice of coefficients is measured at two widths.
The offset c disappears from the return exactly. Include address zero
in the mass so no outside convention for c is needed. -/
noncomputable section
namespace CleanPeaches.WalkScale
open Pulse Complex Finset

def scatter (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :=
  mass (fun i ↦ f i - c) N

def change (f : ℕ → ℝ) (i : ℕ) := f i - f (i/2)

theorem twice (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2*N), f (i/2) = 2 * ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      show (2*n+1)/2=n by omega,show 2*n/2=n by omega]
    ring

theorem change_mass (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    mass (change f) (2*N) ≤ 3 * scatter f c (2*N) := by
  unfold scatter mass
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h (i : ℕ) (_ : i ∈ range (2*N)) :
      |change f i| ≤ |f i-c|+|f (i/2)-c| := by
    rw [abs_sub_comm (f (i/2)) c]
    exact abs_sub_le ..
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,twice (fun i ↦ |f i-c|)]
  have bound : (∑ i ∈ range N, |f i-c|) ≤ ∑ i ∈ range (2*N), |f i-c| :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  linarith only [bound]

theorem changed (f : ℕ → ℝ) (s : ℂ) (N : ℕ) :
    value s (2*N) (change f) = value s (2*N) f - value s N f := by
  rw [← duplicate (by decide : 0 < 2) s N f]
  simp only [value,change,ofReal_sub,sub_mul,sum_sub_distrib]

def difference (s : ℂ) := (2:ℂ)^s - 1

theorem offset {s : ℂ} (p : 0 < s.re) (small : s.re < 1) (hz : riemannZeta s = 0)
    {b N : ℕ} (bp : 0 < b) (large : 2 ≤ N) {x y : ℝ} (unit : |x|+|y| = 1) (c : ℝ) :
    ‖multiplier s b x y‖ * (‖difference s‖ * ‖mainTerm s‖) * (N:ℝ)^s.re ≤
      2*bias s + 3*factor s * scatter (row b x y) c (b*(2*N)) := by
  have off : s ≠ 1 := by rintro rfl; simp at small
  have np : 0 < N := by omega
  let B := multiplier s b x y
  let S := s*(s+1)
  let f := row b x y
  let G (m : ℕ) := B*(m:ℂ)^s*mainTerm s + S*value s (b*m) f
  have top : ‖G (2*N)-G N‖ ≤ 2*bias s :=
    (norm_sub_le ..).trans ((add_le_add (estimate p off hz bp (by omega) unit)
      (estimate p off hz bp large unit)).trans_eq (by ring))
  have eq : (↑(2*N:ℕ):ℂ)^s = (2:ℂ)^s * (N:ℂ)^s := by
    simpa using ofReal_mul_cpow (by norm_num : (0:ℝ) ≤ 2) (N:ℂ) s
  let A := B * (difference s * mainTerm s) * (N:ℂ)^s
  have id : A = G (2*N)-G N - S*value s (2*(b*N)) (change f) := by
    unfold A G difference
    rw [changed,eq,Nat.mul_left_comm b 2 N]
    ring
  have cap : ‖value s (2*(b*N)) (change f)‖ ≤ (1+‖s‖) * (3*scatter f c (2*(b*N))) :=
    (bound p small.le (by positivity) (show change f 0 = 0 by simp [change])).trans
      (mul_le_mul_of_nonneg_left (change_mass f c _) (by positivity))
  have h := norm_sub_le (G (2*N)-G N) (S*value s (2*(b*N)) (change f))
  rw [←id,norm_mul S] at h
  have upper := h.trans (add_le_add top (mul_le_mul_of_nonneg_left cap (norm_nonneg S)))
  unfold A at upper
  rw [norm_mul,norm_mul,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by positivity)] at upper
  rw [Nat.mul_left_comm b 2 N]
  apply upper.trans_eq
  unfold S f factor
  ring

end CleanPeaches.WalkScale

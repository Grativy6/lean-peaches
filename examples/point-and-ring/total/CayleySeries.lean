import CayleyBudget

/-! Reconstruct the signed speed at time three from adjacent moments.
The exponential weights are nonnegative and sum exactly. -/
noncomputable section
namespace RingLab.PressureMoments
open Real Finset RingLab.Mixture RingLab.Gauge
variable {ι : Type} [Fintype ι] (c a : ι → ℝ)

def mass (x : ℝ) (k : ℕ) := x^k / (k.factorial : ℝ)

def term (m : ℕ → ℝ) (x : ℝ) (k : ℕ) := mass x k * (m k + m (k+1))

theorem series (x : ℝ) : HasSum (mass x) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem scalar {a : ℝ} (ha : 0<a) (C q : ℝ) :
    weight C a * (1+z a) * exp ((q/8)*z a) =
      64*exp (q/8)*ω C (width a (1/2) 3) q := by
  have w : width a (1/2) 3 = u a + 4 := by unfold u width;ring
  have p := u_pos ha
  have ex : (q/8)*z a = q/8 + -q/(u a+4) := by
    unfold z
    field_simp
    ring
  rw [w,ex,exp_add,ω]
  unfold weight z
  field_simp
  ring

theorem recover (ha : ∀ i, 0<a i) (q : ℝ) :
    HasSum (term (mark c a) (q/8)) (64*exp (q/8)*g c a (1/2) 3 q) := by
  let b (i : ι) := weight (c i) (a i) * (1+z (a i))
  let f (i : ι) (k : ℕ) := b i * mass ((q/8) * z (a i)) k
  have total (i : ι) (_ : i ∈ univ) : HasSum (f i) (64*exp (q/8)*ω (c i) (width (a i) (1/2) 3) q) := by
    rw [← scalar (ha i)]
    exact (series _).mul_left (b i)
  have h := hasSum_sum total
  rw [g,Finset.mul_sum]
  have eq : term (mark c a) (q/8) = (fun k => ∑ i, f i k) := by
    funext k
    rw [term,mark,mark,← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold f mass b
    rw [mul_pow,pow_succ]
    ring
  rwa [eq]

theorem mark_small {m : ℕ → ℝ}
    (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ 0.000030) (k : ℕ) :
    |m k| ≤ 0.0055 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  have r := cost (k+1)
  rw [sum_range_succ] at r
  have h : 0 ≤ ∑ j ∈ range k, m j^2 := sum_nonneg fun j _ => sq_nonneg _
  linarith

theorem per_term {m : ℕ → ℝ}
    (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ 0.000030)
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |term m x k| ≤ 0.011 * mass x k := by
  have u := mark_small cost k
  have v := mark_small cost (k+1)
  have p : 0 ≤ mass x k := by unfold mass;positivity
  rw [term,abs_mul,abs_of_nonneg p,mul_comm (0.011:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) p

theorem through_time {m : ℕ → ℝ}
    (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ 0.000030)
    {x y : ℝ} (hx : 0≤x) (sum : HasSum (term m x) (64*exp x*y)) :
    |y| ≤ 0.011 / 64 := by
  have hi := hasSum_le (fun j => (abs_le.mp (per_term cost hx j)).2) sum
    ((series x).mul_left 0.011)
  have lo := hasSum_le (fun j => (abs_le.mp (per_term cost hx j)).1)
    ((series x).mul_left 0.011).neg sum
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (exp_pos x); linarith
  · apply le_of_mul_le_mul_left _ (exp_pos x); linarith

end RingLab.PressureMoments

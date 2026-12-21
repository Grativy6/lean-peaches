import Hide

/- Input uncertainty is different from onset uncertainty. These are
   deterministic envelopes, independent of the final read's noise model. -/
noncomputable section
namespace Drops
open Leaky ExamplePrice Tubes Cross Bucket Drain Back

def varies (d : ℝ) (e : ℕ → ℝ) := ∀ i, |e i| ≤ d

def drift (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => speed * drift e n + e n

def onset (t e : ℕ → ℝ) (i : ℕ) := t i - drift e (min (i+1) 249)

def actual (f : ℝ) (t e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => keep 1000 (t n) (speed * actual f t e n + f + e n)

theorem drift_bound {d : ℝ} {e : ℕ → ℝ} (he : varies d e) (n : ℕ) :
    |drift e n| ≤ n*d := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    rw [drift]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ speed from valid_split.1)]
    have h : speed * |drift e n| ≤ |drift e n| :=
      mul_le_of_le_one_left (abs_nonneg _) valid_split.2
    push_cast
    linarith [he n]

theorem shifted {e t : ℕ → ℝ} (he : varies 0.000000001 e) (ht : wiggle 1750000 t) :
    wiggle 2000000 (onset t e) := by
  intro i
  have d := drift_bound he (min (i+1) 249)
  have l : ((min (i+1) 249:ℕ):ℝ) ≤ 249 := by exact_mod_cast (min_le_right (i+1) 249)
  have p := ht i
  unfold onset
  norm_num [rate,S] at p ⊢
  rw [abs_le] at p d ⊢
  constructor <;> linarith [p.1,p.2,d.1,d.2]

theorem translated (f : ℝ) (t e : ℕ → ℝ) (n : ℕ) (hn : n ≤ 249) :
    actual f t e n = states 1000 f (onset t e) n + drift e n := by
  induction n with
  | zero => simp [actual,states,trace,drift]
  | succ n ih =>
    rw [actual,next,input,ih (by omega),onset,min_eq_left hn,drift]
    unfold keep release
    norm_num only [Nat.cast_ofNat]
    rw [show speed*(states 1000 f (onset t e) n + drift e n) + f + e n - t n =
      speed*states 1000 f (onset t e) n + f - (t n - (speed*drift e n + e n)) by ring]
    ring

theorem enough {x y : ℝ} (h : 0.998469 ≤ x) (k : y ≤ 0.9976902) :
    Meter.Meets noise 0.2 y x 0.99808 := by
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.000389)
      (show 0.000389 ≤ 0.99808-y by linarith) 2
    norm_num [noise,kB]
    linarith
  · have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.000389)
      (show 0.000389 ≤ x-0.99808 by linarith) 2
    norm_num [noise,kB]
    linarith

/-- Allow both the delivered amount and the hardware onset to vary.
    One and the same final threshold works for every such pair of paths. -/
theorem noisy_249 {e f t v : ℕ → ℝ} (he : varies 0.000000001 e)
    (hf : varies 0.000000001 f) (ht : wiggle 1750000 t) (hv : wiggle 1750000 v) :
    0.2 ≤ bank speed 2 248 ∧
    Meter.Meets noise 0.2 (actual b v f 249) (actual a t e 249) 0.99808 := by
  have w := shifted he ht
  have z := shifted hf hv
  have law : lawful 1000 2000000 := by norm_num [lawful,S]
  obtain ⟨_,x,y,good,p⟩ := check_ok law w z (init _ _ _) long_boxes
  have last := advance law w z p
  obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
  have l : (998469300000:ℝ) ≤ (nextBox 1000 2000000 A x).l := by
    exact_mod_cast of_decide_eq_true a₁
  have u : ((nextBox 1000 2000000 B y).u:ℝ) ≤ 997689900000 := by
    exact_mod_cast of_decide_eq_true b₁
  have low : (998469300000:ℝ) ≤ S * states 1000 a (onset t e) 249 := l.trans last.1.1
  have high : (S:ℝ) * states 1000 b (onset v f) 249 ≤ 997689900000 := last.2.2.trans u
  norm_num only [S,Nat.cast_ofNat] at low high
  refine ⟨(back_249 w z).2.2.1, enough ?_ ?_⟩
  · rw [translated a t e _ le_rfl]
    have d := (abs_le.mp (drift_bound he 249)).1
    norm_num at d
    linarith only [d,low]
  · rw [translated b v f _ le_rfl]
    have d := (abs_le.mp (drift_bound hf 249)).2
    norm_num at d
    linarith only [d,high]

/-- Once the sets of possible inputs intersect, even the entire stream
    can be identical. This holds before selecting a transfer law. -/
theorem source_overlap (d : ℝ) :
    (∃ e f, varies d e ∧ varies d f ∧ (fun i => a+e i) = (fun i => b+f i)) ↔
    delta / 2 ≤ d := by
  constructor
  · rintro ⟨e,f,h,k,s⟩
    have eq : a + e 0 = b + f 0 := congrFun s 0
    unfold delta
    linarith [(abs_le.mp (h 0)).2,(abs_le.mp (k 0)).1]
  · intro h
    have p : 0 ≤ delta / 2 := by linarith [delta_bounds.1]
    refine ⟨fun _ => delta/2,fun _ => -(delta/2),fun i => ?_,fun i => ?_,?_⟩
    · rwa [abs_of_nonneg p]
    · rwa [abs_neg,abs_of_nonneg p]
    · funext i
      unfold delta
      ring

end Drops

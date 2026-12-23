import FixedCommon

/- A support point on a fixed normalized conic makes every sufficiently
   long cut read at high order. The nonintegral leading coefficient
   excludes an unbounded sequence of such points. -/
noncomputable section
namespace Stripes.Fixed
open Center SquareTest Polynomial

variable {n m b i S σ h v : ℕ} {e f g : ℚ}

structure Point (b i S σ : ℕ) (e f g : ℚ) (m : ℕ) where
  k : ℕ
  z : ℕ
  depth : ℕ
  old : 4 ≤ depth
  seed : Frequency.Seed k (i+z) depth
  width : 2^m ≤ z
  size : k ≤ 2^(2*m)
  x : ℚ
  y : ℚ
  l : ℕ
  price : Exact x l
  low : m ≤ l+σ
  high : l ≤ 2*m
  deep : High y l
  equation : y=e*x*x+f*x*y+g*y*y
  address : (z:ℚ)=x*2^σ
  input : (k:ℚ)=b+S*(2:ℚ)^(σ-i)*x+2^σ*y

theorem Point.paid (t : Point b i S σ e f g m) (ok : Large n σ i m) :
    High (Slide.shortMoment t.k (i+t.z) (initialCut n m)) (n*(t.l:ℤ)) := by
  have thick := ok.below
  have width := t.width
  have next := (Frequency.seed_small t.seed).1
  have log := (Nat.log_mono_right t.size).trans (Nat.log_pow (by decide) (2*m)).le
  have early := Seeds.seed_precision t.old t.seed
  have size := (Nat.log_mono_right next).trans log
  have high := Nat.mul_le_mul_left n t.high
  have need : n*t.l+2*m ≤ initialCut n m := by unfold initialCut;nlinarith only [high]
  have level : High (Slide.shortMoment t.k (i+t.z) (initialCut n m)) (↑(n*t.l:ℕ)) := by
    apply Slide.truncate (by omega) next log (by omega)
    exact early.of_le (by omega)
  simpa only [Nat.cast_mul] using level

theorem Point.input_near (t : Point b i S σ e f g m) (ok : Curve e f g v) (n : ℕ) :
    High ((model b S i σ e f g n).eval t.x-t.k) (n*(t.l:ℤ)) := by
  have close := branch_approx ok (Int.natCast_nonneg _) t.price.high t.deep t.equation n
  have lift := ((exact_two σ).high.mul close).neg
  rw [model_eval,t.input]
  convert lift.of_le (by linarith : (n:ℤ)*t.l ≤ σ+((n:ℤ)+1)*t.l) using 1
  ring

theorem Point.all_reads (t : Point b i S σ e f g m) (curve : Curve e f g v)
    (ok : Large n σ i m) (U : ℕ) (hi : initialCut n m ≤ U) :
    reads (test (model b S i σ e f g n) i σ n U) n t.l := by
  have size := ok.old.trans ok.cover
  have cost := model_cost curve b S i σ n
  have first := local_read cost t.price (ok.geometric (by exact_mod_cast t.low))
    (t.input_near curve n) t.address size (t.paid ok)
  exact ⟨t.x,t.price,common_read cost (model_start _ _ _ _ _ _ _ _) ok hi
    (t.price.high.of_le (by omega)) (by exact_mod_cast t.high) first⟩

theorem conic_finite (index : i ≤ σ) (start : b < i) (small : S ≤ 2^i)
    (curve : Curve e f g v) :
    ∃ T : ℕ, ∀ m ≥ T, ¬Nonempty (Point b i S σ e f g m) := by
  by_contra! again
  obtain ⟨R,ok⟩ := has_room index v
  obtain ⟨T,ready⟩ := eventually_large (degreeAt R) σ i
  apply finite_cuts (B:=chosen i R) (fun _ => test_degree _ _ _ _ _)
    (fun _ hi => leading ok curve start small hi)
  intro h
  obtain ⟨m,late,⟨t⟩⟩ := again (max T (h+σ))
  refine ⟨t.l,by have := t.low;omega,initialCut (degreeAt R) m,?_⟩
  exact fun U above => t.all_reads curve (ready m (by omega)) U above

end Stripes.Fixed

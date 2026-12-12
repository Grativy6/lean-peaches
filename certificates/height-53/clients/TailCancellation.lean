import clients.PaidWindow

/-! The price of turning both endpoint errors in the same direction. -/
namespace CleanPeaches.TailCancellation
open Finset ResidueRow MovingPair PaidWindow

def err (H k : ℕ) : ℚ := 1 - (base H).value k

def weight (i : ℕ) : ℚ := 1 / (((i : ℚ)+1)*(i+2))

def aligned (H W : ℕ) : ℚ := ∑ i ∈ range W,
  ((|err H (i+1)| + |err (2*H) (i+1)|)/2)^2 * weight i

def credit (H W : ℕ) : ℚ := ∑ i ∈ range W,
  max (-(err H (i+1)*err (2*H) (i+1))) 0 * weight i

theorem sign_price (x y : ℚ) :
    ((x+y)/2)^2 + max (-(x*y)) 0 = ((|x|+|y|)/2)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,max_eq_right (neg_nonpos.mpr (mul_nonneg hx hy))]
    ring
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx hy))]
    ring
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hx hy))]
    ring
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,max_eq_right (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos hx hy))]
    ring

theorem accounting (H W : ℕ) : through (dyadic H) W + credit H W = aligned H W := by
  unfold through credit aligned
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have mid : 1-(dyadic H).value (i+1) = (err H (i+1)+err (2*H) (i+1))/2 := by
    rw [dyadic,midpoint_reading]
    unfold err
    ring
  simp only [cellCharge,mid,div_eq_mul_inv,weight,one_mul]
  have h := sign_price (err H (i+1)) (err (2*H) (i+1))
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  linear_combination (((i:ℚ)+1)*(i+2))⁻¹ * h

theorem enough_credit (H : ℕ) (target : ℚ) :
    (dyadic H).bill H ≤ target ↔
      aligned H ((dyadic H).window H)-target ≤ credit H ((dyadic H).window H) := by
  have eq := accounting H ((dyadic H).window H)
  change (dyadic H).bill H + _ = _ at eq
  constructor <;> intro h <;> linarith only [eq,h]

theorem square_iff (H : ℕ) :
    ((dyadic H).bill H)^2 ≤ (H:ℚ)+1 ↔
      (aligned H ((dyadic H).window H) : ℝ) - Real.sqrt ((H:ℝ)+1) ≤
        (credit H ((dyadic H).window H) : ℝ) := by
  let W := (dyadic H).window H
  have eqQ : (dyadic H).bill H + credit H W = aligned H W := accounting H W
  have eq : ((dyadic H).bill H : ℝ) + (credit H W : ℝ) = (aligned H W : ℝ) := by exact_mod_cast eqQ
  have nn : (0 : ℝ) ≤ ((dyadic H).bill H : ℝ) := by exact_mod_cast bill_nonneg (dyadic H) H
  have root := Real.le_sqrt nn (show 0 ≤ (H:ℝ)+1 by positivity)
  constructor
  · intro h
    have under := root.mpr (by exact_mod_cast h)
    change (aligned H W : ℝ) - _ ≤ (credit H W : ℝ)
    linarith only [eq, under]
  · intro h
    change (aligned H W : ℝ) - _ ≤ (credit H W : ℝ) at h
    have under : ((dyadic H).bill H : ℝ) ≤ Real.sqrt ((H:ℝ)+1) := by linarith only [eq,h]
    exact_mod_cast root.mp under

/-- Pointwise opposition can remove only the overlap in the two magnitudes. -/
def mismatch (H W : ℕ) : ℚ := ∑ i ∈ range W,
  ((|err H (i+1)|-|err (2*H) (i+1)|)/2)^2 * weight i

def reinforcement (H W : ℕ) : ℚ := ∑ i ∈ range W,
  max (err H (i+1)*err (2*H) (i+1)) 0 * weight i

theorem mismatch_price (x y : ℚ) :
    ((x+y)/2)^2 = ((|x|-|y|)/2)^2 + max (x*y) 0 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,max_eq_left (mul_nonneg hx hy)]; ring
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx hy)]; ring
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,max_eq_right (mul_nonpos_of_nonpos_of_nonneg hx hy)]; ring
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,max_eq_left (mul_nonneg_of_nonpos_of_nonpos hx hy)]; ring

theorem remaining (H W : ℕ) :
    through (dyadic H) W = mismatch H W + reinforcement H W := by
  unfold through mismatch reinforcement
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have mid : 1-(dyadic H).value (i+1) = (err H (i+1)+err (2*H) (i+1))/2 := by
    rw [dyadic,midpoint_reading]; unfold err; ring
  simp only [cellCharge,mid,div_eq_mul_inv,weight,one_mul]
  have h := mismatch_price (err H (i+1)) (err (2*H) (i+1))
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  linear_combination (((i:ℚ)+1)*(i+2))⁻¹*h

/-- The two extreme sign choices bracket the actual cost, at any common window. -/
theorem best_and_worst (H W : ℕ) :
    mismatch H W ≤ through (dyadic H) W ∧ through (dyadic H) W ≤ aligned H W := by
  have hp : 0 ≤ reinforcement H W := sum_nonneg (fun i _ ↦
    mul_nonneg (le_max_right _ _) (by unfold weight; positivity))
  have hn : 0 ≤ credit H W := sum_nonneg (fun i _ ↦
    mul_nonneg (le_max_right _ _) (by unfold weight; positivity))
  constructor <;> linarith only [remaining H W,accounting H W,hp,hn]

def magnitude (H k : ℕ) : ℚ := (|err H k|+|err (2*H) k|)/2

def alignedCell (H i : ℕ) : ℚ := (magnitude H (i+1))^2 * weight i

private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := by unfold weight; positivity

theorem aligned_summable (H : ℕ) : Summable fun i ↦ (alignedCell H i : ℝ) := by
  let both (i : ℕ) := (((base H).cellCharge i : ℝ) + ((base (2*H)).cellCharge i : ℝ))/2
  have finite : Summable both := ((base H).hasSum_cellCharges.summable.add
    (base (2*H)).hasSum_cellCharges.summable).div_const 2
  apply Summable.of_nonneg_of_le (fun i ↦ Rat.cast_nonneg.mpr (mul_nonneg (sq_nonneg _) (weight_nonneg i))) _ finite
  intro i
  let x := err H (i+1)
  let y := err (2*H) (i+1)
  have signs : ((|x|+|y|)/2)^2 ≤ (x^2+y^2)/2 := by
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have pos := mul_le_mul_of_nonneg_right signs (weight_nonneg i)
  have rational : alignedCell H i ≤ ((base H).cellCharge i+(base (2*H)).cellCharge i)/2 := by
    unfold alignedCell magnitude cellCharge weight at *
    dsimp only [x,y,err] at pos ⊢
    convert pos using 1
    ring
  change (alignedCell H i : ℝ) ≤ (((base H).cellCharge i : ℝ)+((base (2*H)).cellCharge i : ℝ))/2
  exact_mod_cast rational

/-- A uniform ceiling on both absolute errors, averaged, covers every omitted
cell beyond T. The right side can be verified with finitely many numbers. -/
theorem aligned_tail (H T : ℕ) {C : ℚ} (cap : ∀ k, magnitude H k ≤ C) :
    (∑' i, (alignedCell H i : ℝ)) ≤ (aligned H T : ℝ)+(C:ℝ)^2/(T+1) := by
  have bound (i : ℕ) : -(C:ℝ)^2/(((i:ℝ)+1)*(i+2)) ≤ -(alignedCell H i : ℝ) := by
    have hp : 0 ≤ magnitude H (i+1) := by unfold magnitude; positivity
    have upper := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (cap _) 2) (weight_nonneg i)
    have q : alignedCell H i ≤ C^2 / (((i:ℚ)+1)*(i+2)) := by
      simpa only [alignedCell,weight,div_eq_mul_inv,one_mul] using upper
    rw [neg_div]
    exact neg_le_neg (by exact_mod_cast q)
  have endBound := tail_lower (aligned_summable H).hasSum.neg
    (B:=(C:ℝ)^2) (fun i ↦ by simpa only [neg_div] using bound i) T
  have head : ∑ i ∈ range T, (alignedCell H i : ℝ) = (aligned H T : ℝ) := by
    simp [aligned,alignedCell,magnitude]
  simp only [sum_neg_distrib,head] at endBound
  linarith only [endBound]

theorem whole_le_aligned (H : ℕ) :
    (dyadic H).energy ≤ ∑' i, (alignedCell H i : ℝ) := by
  rw [←(dyadic H).hasSum_cellCharges.tsum_eq]
  apply (dyadic H).hasSum_cellCharges.summable.tsum_le_tsum _ (aligned_summable H)
  intro i
  have h := mul_le_mul_of_nonneg_right
    (show ((err H (i+1)+err (2*H) (i+1))/2)^2 ≤ (magnitude H (i+1))^2 by
      unfold magnitude
      rw [←sign_price]; exact le_add_of_nonneg_right (le_max_right _ _)) (weight_nonneg i)
  have mid : 1-(dyadic H).value (i+1) = (err H (i+1)+err (2*H) (i+1))/2 := by
    rw [dyadic,midpoint_reading]; unfold err; ring
  have q : (dyadic H).cellCharge i ≤ alignedCell H i := by
    unfold cellCharge alignedCell
    rw [mid]
    simpa only [weight,div_eq_mul_inv,one_mul] using h
  exact_mod_cast q

/-- At a prime outside the support, a row that fits address one has a unit
reading jump. This holds for both constituents and hence for their midpoint. -/
theorem prime_step (r : ResidueRow) (first : r.value 1 = 1) {p : ℕ}
    (prime : Nat.Prime p) (outside : p ∉ r.support) :
    r.value p-r.value (p-1) = 1 := by
  have atOne := PrefixRigidity.jump r 0
  have atPrime := PrefixRigidity.jump r (p-1)
  have zero : r.value 0 = 0 := by simp [value,rowSum]
  simp only [Nat.zero_add,Nat.divisors_one,sum_singleton,zero,first,sub_zero] at atOne
  rw [Nat.sub_add_cancel prime.one_le,prime.divisors,sum_insert (by simpa using prime.ne_one.symm),
    sum_singleton,show r.coeff p = 0 by simp [coeff,outside],add_zero] at atPrime
  linarith only [atPrime,atOne]

/-- For a unit step, two neighboring addresses have a minimum joint charge. -/
theorem adjacent_floor {p x : ℚ} (hp : 1 < p) :
    1/(2*p^2) ≤ x^2/((p-1)*p) + (x-1)^2/(p*(p+1)) := by
  have pos : 0 < p := by linarith
  have ident : x^2/((p-1)*p)+(x-1)^2/(p*(p+1))-1/(2*p^2)
      = (2*p*x-(p-1))^2/(2*p^2*(p-1)*(p+1)) := by
    field_simp
    ring
  have nn : 0 ≤ (2*p*x-(p-1))^2/(2*p^2*(p-1)*(p+1)) := by positivity
  linarith only [ident,nn]

end CleanPeaches.TailCancellation

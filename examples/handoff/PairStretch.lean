import HiddenSimplex

/-!
# What the pair sums remember

This file uses the actual Porch definitions of marks, counts, reports, hidden
sums and corners. No assumption about the spacing of individual marks is used.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex
open scoped RealInnerProductSpace

namespace PairStretch

variable {d T : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {p : Mark d → E} {r : ℝ}

/-- A pair cancels in the balance, but contributes this vector to the full sum. -/
noncomputable def pair (p : Mark d → E) (i : Fin d) : E := p (i,true) + p (i,false)

theorem by_axis (p : Mark d → E) (c : Diagonal.Counts d) :
    batch p c = ∑ i, (((c i).1 : ℝ) • p (i,true) + ((c i).2 : ℝ) • p (i,false)) := by
  simp [batch, Fintype.sum_prod_type, HiddenSimplex.multiplicity, add_comm]

theorem expansion (p : Mark d → E) (z : Fin d → ℤ) (a : Fin d → ℕ) :
    hidden p z a = hidden p z 0 + ∑ i, (a i : ℝ) • pair p i := by
  rw [HiddenSimplex.hidden, HiddenSimplex.hidden, by_axis, by_axis, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [Diagonal.restore, pair, add_smul, smul_add, add_add_add_comm]

theorem difference (p : Mark d → E) (z : Fin d → ℤ) (a b : Fin d → ℕ) :
    hidden p z a - hidden p z b =
      ∑ i, ((a i : ℝ) - b i) • pair p i := by
  rw [expansion p z a, expansion p z b, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  simp only [sub_smul]

theorem single_corner (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (i : Fin d) :
    hidden p z (corner T i) = hidden p z 0 + (T : ℝ) • pair p i := by
  rw [expansion]
  simp [corner, ite_smul]

theorem corner_distance (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (i j : Fin d) :
    dist (hidden p z (corner T i)) (hidden p z (corner T j)) =
      (T : ℝ) * dist (pair p i) (pair p j) := by
  rw [single_corner, single_corner, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg T), dist_eq_norm]

/-- Cancel T only for a positive number of pairs. With r > 0 these are
the labeled corners of a regular simplex. -/
theorem corner_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (r : ℝ) :
    EqualGaps (fun i => hidden p z (corner T i)) ((T : ℝ)*r) ↔
      EqualGaps (pair p) r := by
  have ht : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  constructor
  · intro h i j hij
    apply mul_left_cancel₀ ht
    rw [← corner_distance p z]
    exact h i j hij
  · intro h i j hij
    rw [corner_distance, h i j hij]

theorem zero_budget (p : Mark d → E) (z : Fin d → ℤ) (i : Fin d) :
    hidden p z (corner 0 i) = hidden p z 0 := by
  simp [single_corner]

/-- The squared length formula uses only the pair sums. -/
theorem lattice (hp : EqualGaps (pair p) r) (z : Fin d → ℤ) {a b : Fin d → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) :
    dist (hidden p z a) (hidden p z b)^2 =
      r^2 / 2 * ∑ i, ((a i : ℝ) - b i)^2 := by
  rw [dist_eq_norm, difference]
  apply zero_sum_metric hp
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (by exact_mod_cast hs)

def LatticeLaw (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (r : ℝ) : Prop :=
  ∀ a b : Fin d → ℕ, ∑ i, a i = T → ∑ i, b i = T →
    dist (hidden p z a) (hidden p z b)^2 =
      r^2 / 2 * ∑ i, ((a i : ℝ) - b i)^2

private theorem separated (T : ℕ) (i j : Fin d) (hne : i ≠ j) :
    (∑ k, ((corner T i k : ℝ) - corner T j k)^2) = 2*(T:ℝ)^2 := by
  calc
    _ = ∑ k, ((if k = i then (T:ℝ)^2 else 0) + if k = j then (T:ℝ)^2 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hi : k = i
      · subst k
        simp [corner, hne]
      · by_cases hj : k = j <;> simp [corner, hi, hj, hne.symm]
    _ = _ := by simp [sum_add_distrib, two_mul]

/-- It suffices to test the formula on a single fixed positive budget. -/
theorem lattice_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (hr : 0 ≤ r) :
    LatticeLaw p z T r ↔ EqualGaps (pair p) r := by
  constructor
  · intro h
    apply (corner_iff p z hT r).mp
    intro i j hij
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (Nat.cast_nonneg T) hr)).mp
    rw [h _ _ (corner_sum T i) (corner_sum T j), separated T i j hij]
    ring
  · intro hp a b ha hb
    exact lattice hp z (ha.trans hb.symm)

theorem simplex_dimension (hp : EqualGaps (pair p) r) (hr : 0 < r)
    (z : Fin d → ℤ) (hT : 0 < T) (hd : 0 < d) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (fun i => hidden p z (corner T i)))) = d-1 := by
  have pos := mul_pos (Nat.cast_pos.mpr hT : 0 < (T:ℝ)) hr
  apply (HistorySimplex.independent pos ((corner_iff p z hT r).mpr hp)).finrank_vectorSpan
  rw [Fintype.card_fin]
  omega

/-- The whole fixed-budget cloud spans exactly the same space as its corners.
This step uses the Porch barycentric formula and needs no regularity. -/
theorem span_corners (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (hd : 0 < d) :
    vectorSpan ℝ (cloud p z T) =
      vectorSpan ℝ (Set.range (fun i => hidden p z (corner T i))) := by
  let v := fun i => hidden p z (corner T i)
  let W := vectorSpan ℝ (Set.range v)
  have sub : Set.range v ⊆ cloud p z T := by
    rintro _ ⟨i,rfl⟩
    exact ⟨corner T i, corner_sum T i, rfl⟩
  refine le_antisymm ?_ (vectorSpan_mono ℝ sub)
  let j : Fin d := ⟨0,hd⟩
  rw [vectorSpan_eq_span_vsub_set_right ℝ (sub (Set.mem_range_self j))]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨a,ha,rfl⟩, rfl⟩
  change hidden p z a - v j ∈ W
  apply (W.smul_mem_iff (Nat.cast_ne_zero.mpr hT.ne' : (T:ℝ) ≠ 0)).mp
  have hw : ∑ i, (a i : ℝ) = T := by exact_mod_cast ha
  have hm : ∑ i, (a i : ℝ) • (v i - v j) ∈ W := by
    refine W.sum_mem fun i _ => W.smul_mem _ ?_
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
  rw [smul_sub, ← barycentric p z ha]
  simpa only [smul_sub, sum_sub_distrib, ← sum_smul, hw] using hm

theorem full_dimension (hp : EqualGaps (pair p) r) (hr : 0 < r)
    (z : Fin d → ℤ) (hT : 0 < T) (hd : 0 < d) :
    Module.finrank ℝ (vectorSpan ℝ (cloud p z T)) = d-1 := by
  rw [span_corners p z hT hd]
  exact simplex_dimension hp hr z hT hd

/-- Distinct allocations in a fixed report remain distinct positions. -/
theorem recover (hp : EqualGaps (pair p) r) (hr : 0 < r)
    (z : Fin d → ℤ) {a b : Fin d → ℕ} (hs : ∑ i, a i = ∑ i, b i)
    (he : hidden p z a = hidden p z b) : a = b := by
  have h := lattice hp z hs
  rw [he, dist_self, zero_pow (by decide : 2 ≠ 0)] at h
  have pos : 0 < r^2 / 2 := div_pos (pow_pos hr 2) (by norm_num)
  have hz := (mul_eq_zero.mp h.symm).resolve_left pos.ne'
  have hz' := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((a i : ℝ) - b i))).mp hz
  funext i
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp (hz' i (mem_univ i))))

/-! ## Comparing two entire drawings, even irregular ones -/

/-- A distance table on the d pair sums determines the whole fixed-report
metric. Weighted squared distances work in any real inner product space. -/
theorem via_table (p : Mark d → E) (z : Fin d → ℤ) {a b : Fin d → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) :
    dist (hidden p z a) (hidden p z b)^2 =
      (-(∑ i, ∑ j, ((a i : ℝ) - b i) * ((a j : ℝ) - b j) *
        dist (pair p i) (pair p j)^2)) / 2 := by
  let w : Fin d → ℝ := fun i => (a i : ℝ) - b i
  have hw : ∑ i, w i = 0 := by
    simp only [w, sum_sub_distrib]
    exact sub_eq_zero.mpr (by exact_mod_cast hs)
  rw [dist_eq_norm, difference, ← real_inner_self_eq_norm_sq]
  simpa only [w, dist_eq_norm, pow_two] using
    inner_sum_smul_sum_smul_of_sum_eq_zero (pair p) hw (pair p) hw

/-- A single positive layer detects exactly the labeled pair distances.
The marks may even live in different spaces and the balances may differ. -/
theorem same_metric_iff (p : Mark d → E) (q : Mark d → F)
    (z y : Fin d → ℤ) (hT : 0 < T) :
    (∀ a b : Fin d → ℕ, ∑ i, a i = T → ∑ i, b i = T →
      dist (hidden p z a) (hidden p z b) = dist (hidden q y a) (hidden q y b)) ↔
    (∀ i j, dist (pair p i) (pair p j) = dist (pair q i) (pair q j)) := by
  constructor
  · intro h i j
    have v := h _ _ (corner_sum T i) (corner_sum T j)
    rw [corner_distance, corner_distance] at v
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hT.ne' : (T : ℝ) ≠ 0) v
  · intro h a b ha hb
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [via_table p z (ha.trans hb.symm), via_table q y (ha.trans hb.symm)]
    simp_rw [h]

/-! ## Distortion of the original marks -/

/-- Push the two marks on each axis in opposite directions. -/
noncomputable def bend (p : Mark d → E) (v : Fin d → E) (x : Mark d) : E :=
  if x.2 then p x + v x.1 else p x - v x.1

omit [InnerProductSpace ℝ E] in
theorem pair_bend (p : Mark d → E) (v : Fin d → E) :
    pair (bend p v) = pair p := by
  funext i
  simp [pair, bend, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

omit [InnerProductSpace ℝ E] in
/-- Every change preserving the pair sums has exactly this form. -/
theorem same_pairs_iff (p q : Mark d → E) :
    pair q = pair p ↔ ∃ v, q = bend p v := by
  constructor
  · intro h
    refine ⟨fun i => q (i,true) - p (i,true), ?_⟩
    funext x
    obtain ⟨i,b⟩ := x
    have e := congrFun h i
    unfold pair at e
    cases b
    · change q (i,false) = p (i,false) - (q (i,true) - p (i,true))
      rw [← add_right_inj (q (i,true)), e]
      abel
    · change q (i,true) = p (i,true) + (q (i,true) - p (i,true))
      abel
  · rintro ⟨v, rfl⟩
    exact pair_bend _ _

theorem batch_bend (p : Mark d → E) (v : Fin d → E) (c : Diagonal.Counts d) :
    batch (bend p v) c =
      batch p c + ∑ i, (Diagonal.balance c i : ℝ) • v i := by
  rw [by_axis, by_axis, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [bend, Diagonal.balance, smul_add, smul_sub, sub_smul]
  abel

/-- The translation is fixed by the signed balance alone. -/
theorem translation (p : Mark d → E) (v : Fin d → E) (z : Fin d → ℤ) (a : Fin d → ℕ) :
    hidden (bend p v) z a = hidden p z a + ∑ i, (z i : ℝ) • v i := by
  rw [HiddenSimplex.hidden, HiddenSimplex.hidden, batch_bend, Diagonal.balance_restore]

theorem bend_distance (p : Mark d → E) (v : Fin d → E) (z : Fin d → ℤ)
    (a b : Fin d → ℕ) :
    dist (hidden (bend p v) z a) (hidden (bend p v) z b) =
      dist (hidden p z a) (hidden p z b) := by
  rw [translation, translation, dist_add_right]

/-- This is genuine freedom. Choose the vector from minus to plus on every axis.
The pair sums and every same-balance distance still agree with the originals. -/
theorem prescribe (p : Mark d → E) (target : Fin d → E) :
    ∃ q : Mark d → E, pair q = pair p ∧
      (∀ i, q (i,true) - q (i,false) = target i) ∧
      (∀ z a b, dist (hidden q z a) (hidden q z b) = dist (hidden p z a) (hidden p z b)) := by
  let v := fun i => (1/2:ℝ) • (target i - (p (i,true) - p (i,false)))
  refine ⟨bend p v, pair_bend _ _, ?_, bend_distance p v⟩
  intro i
  have twice : v i + v i = target i - (p (i,true) - p (i,false)) := by
    unfold v
    rw [← add_smul, show (1/2:ℝ) + 1/2 = 1 by norm_num, one_smul]
  change (p (i,true) + v i) - (p (i,false) - v i) = target i
  calc
    _ = p (i,true) - p (i,false) + (v i + v i) := by abel
    _ = _ := by rw [twice]; abel

/-- Each axis can choose its own nonnegative multiplier. -/
theorem scale_gaps (p : Mark d → E) (k : Fin d → ℝ) (hk : ∀ i, 0 ≤ k i) :
    ∃ q : Mark d → E, pair q = pair p ∧
      (∀ i, dist (q (i,true)) (q (i,false)) = k i * dist (p (i,true)) (p (i,false))) ∧
      (∀ z a b, dist (hidden q z a) (hidden q z b) = dist (hidden p z a) (hidden p z b)) := by
  obtain ⟨q,hp,ht,h⟩ := prescribe p (fun i => k i • (p (i,true) - p (i,false)))
  refine ⟨q,hp,?_,h⟩
  intro i
  rw [dist_eq_norm, ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk i), dist_eq_norm]

/-- Arbitrarily large new separation, even if the old marks were equidistant. -/
theorem unbounded_gap (p : Mark d → E) (u : E) (hu : ‖u‖ = 1)
    (i : Fin d) (B : ℝ) :
    ∃ q : Mark d → E, pair q = pair p ∧ B < dist (q (i,true)) (q (i,false)) ∧
      ∀ z a b, dist (hidden q z a) (hidden q z b) = dist (hidden p z a) (hidden p z b) := by
  obtain ⟨q,hp,ht,hm⟩ := prescribe p (fun _ => (|B|+1) • u)
  refine ⟨q,hp,?_,hm⟩
  rw [dist_eq_norm, ht, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ |B|+1 by linarith [abs_nonneg B])]
  linarith [le_abs_self B]

/-! ## A tetrahedron from eight unequally spaced marks -/

noncomputable def skew (x : Mark 4) : Space 4 :=
  if x.2 then ((x.1.val : ℝ) + 2) • profile x.1
  else (-((x.1.val : ℝ) + 1)) • profile x.1

theorem skew_pairs : pair skew = @profile 4 := by
  funext i
  change ((i.val:ℝ) + 2) • profile i + (-((i.val:ℝ) + 1)) • profile i = _
  rw [← add_smul, show (i.val:ℝ) + 2 + -((i.val:ℝ)+1) = 1 by ring, one_smul]

theorem skew_gap (i : Fin 4) :
    dist (skew (i,true)) (skew (i,false)) = 2*(i.val:ℝ) + 3 := by
  rw [dist_eq_norm]
  change ‖((i.val:ℝ)+2) • profile i - (-((i.val:ℝ)+1)) • profile i‖ = _
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.val])]
  simp [profile]
  ring

theorem skew_injective : Function.Injective skew := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have e := congrArg (fun x : Space 4 => x i) h
  have nonneg : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  by_cases he : i = j
  · subst j
    cases s <;> cases t <;> simp [skew, profile_answer] at e ⊢ <;> linarith
  · cases s <;> cases t <;> simp [skew, profile_answer, he] at e <;> linarith

theorem skew_not_equal : ¬ ∃ r, EqualGaps skew r := by
  rintro ⟨r,h⟩
  have e : dist (skew (0,true)) (skew (0,false)) =
      dist (skew (1,true)) (skew (1,false)) :=
    (h _ _ (by decide)).trans (h _ _ (by decide)).symm
  rw [skew_gap, skew_gap] at e
  norm_num at e

theorem skew_regular (z : Fin 4 → ℤ) (hT : 0 < T) :
    EqualGaps (fun i => hidden skew z (corner T i)) ((T:ℝ) * Real.sqrt 2) ∧
    LatticeLaw skew z T (Real.sqrt 2) := by
  rw [corner_iff skew z hT, lattice_iff skew z hT (Real.sqrt_nonneg _), skew_pairs]
  exact ⟨profile_gaps 4, profile_gaps 4⟩

/-- One net positive on A. The 165 positions all translate by v A. -/
noncomputable def netA : Fin 4 → ℤ := fun i => if i = 0 then 1 else 0

theorem seventeen_moves (p : Mark 4 → E) (v : Fin 4 → E) :
    Nat.card (Diagonal.Fiber netA 17) = 165 ∧
    ∀ a, hidden (bend p v) netA a = hidden p netA a + v 0 := by
  constructor
  · have h : Diagonal.visible netA = 1 := by decide
    rw [HiddenSimplex.count_at_eight 4 netA h]
    decide
  · intro a
    rw [translation]
    simp [netA, ite_smul]

/-- The workshop's 100× experiment. Only the within-axis gaps are scaled. -/
theorem hundredfold :
    ∃ q : Mark 4 → Space 4, pair q = @profile 4 ∧
      (∀ i, dist (q (i,true)) (q (i,false)) = 100 * (2*(i.val:ℝ) + 3)) ∧
      (∀ z a b, dist (hidden q z a) (hidden q z b) = dist (hidden skew z a) (hidden skew z b)) := by
  obtain ⟨q,hp,hg,h⟩ := scale_gaps skew (fun _ => 100) (fun _ => by norm_num)
  exact ⟨q,hp.trans skew_pairs,fun i => by rw [hg, skew_gap],h⟩

end PairStretch

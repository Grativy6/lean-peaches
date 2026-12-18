import HiddenSimplex

/-!
# What makes the hidden simplex regular?

We keep the original signed-count report, hence also the original meaning
of a cancelling pair. The lift p is now arbitrary. Its pair sums control
all differences at a fixed report. Neither sign alone needs equal gaps.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex

namespace PairSums

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : Mark d → E} {T : ℕ} {L : ℝ}

/-- The cost in the full space of introducing one cancelling pair. -/
noncomputable def pair (p : Mark d → E) (i : Fin d) : E := p (i,true) + p (i,false)

noncomputable def vertices (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (i : Fin d) : E :=
  hidden p z (corner T i)

/-- No metric hypotheses. The zero-pair sum is a common translation. -/
theorem decompose (p : Mark d → E) (z : Fin d → ℤ) (a : Fin d → ℕ) :
    hidden p z a = hidden p z 0 + ∑ i, (a i : ℝ) • pair p i := by
  rw [HiddenSimplex.hidden, HiddenSimplex.hidden, batch, batch, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [HiddenSimplex.multiplicity, Diagonal.restore, pair, add_smul, smul_add]
  abel

theorem difference (p : Mark d → E) (z : Fin d → ℤ) (a b : Fin d → ℕ) :
    hidden p z a - hidden p z b =
      ∑ i, ((a i : ℝ) - b i) • pair p i := by
  rw [decompose p z a, decompose p z b, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  simp only [sub_smul]

theorem vertex_formula (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (i : Fin d) :
    vertices p z T i = hidden p z 0 + (T : ℝ) • pair p i := by
  rw [vertices, decompose]
  simp [corner, ite_smul]

theorem vertex_distance (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (i j : Fin d) :
    dist (vertices p z T i) (vertices p z T j) = (T : ℝ) * dist (pair p i) (pair p j) := by
  rw [vertex_formula, vertex_formula, dist_add_left, dist_smul₀, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]

/-- The hidden convex hull has exactly the hull of the labelled corners.
Their extremality is not assumed. They could be redundant for a bad lift. -/
theorem hull_eq (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) :
    convexHull ℝ (cloud p z T) = convexHull ℝ (Set.range (vertices p z T)) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨a, ha, rfl⟩
    have hs : ∑ i, (a i : ℝ) = T := by exact_mod_cast ha
    have hp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hh := univ.centerMass_mem_convexHull
      (w := fun i => (a i : ℝ)) (z := vertices p z T)
      (fun i _ => Nat.cast_nonneg _) (hs.symm ▸ hp : 0 < ∑ i, (a i : ℝ))
      (s := Set.range (vertices p z T)) (fun i _ => Set.mem_range_self i)
    rw [Finset.centerMass, hs] at hh
    simpa only [vertices, barycentric p z ha, inv_smul_smul₀ hp.ne'] using hh
  · apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨corner T i, corner_sum T i, rfl⟩

/-- Plain simplex with all d labelled corners. -/
theorem simplex_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) :
    AffineIndependent ℝ (vertices p z T) ↔ AffineIndependent ℝ (pair p) := by
  let u : ℝˣ := Units.mk0 (T:ℝ) (Nat.cast_ne_zero.mpr hT.ne')
  have eq : vertices p z T = hidden p z 0 +ᵥ (u • pair p) := by
    funext i
    exact vertex_formula p z T i
  rw [eq, affineIndependent_vadd, affineIndependent_smul]

/-- At a positive budget, one report's labelled corner distances already
give the necessary and sufficient condition at a prescribed scale. -/
theorem regular_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (L : ℝ) :
    EqualGaps (vertices p z T) (T * L) ↔ EqualGaps (pair p) L := by
  simp only [EqualGaps, vertex_distance, mul_right_inj' (Nat.cast_ne_zero.mpr hT.ne' :
    (T : ℝ) ≠ 0)]

/-- The same equivalence with the common edge length left unspecified. -/
theorem any_scale_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) :
    (∃ s : ℝ, 0 < s ∧ EqualGaps (vertices p z T) s) ↔
    (∃ L : ℝ, 0 < L ∧ EqualGaps (pair p) L) := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨s/T, div_pos hs ht, (regular_iff p z hT _).mp ?_⟩
    rwa [mul_div_cancel₀ _ ht.ne']
  · rintro ⟨l,hl,he⟩
    exact ⟨T*l,mul_pos ht hl,(regular_iff p z hT l).mpr he⟩

/-- Equal pair gaps suffice for every lattice distance in every report. -/
theorem lattice (h : EqualGaps (pair p) L) (z : Fin d → ℤ) {a b : Fin d → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) :
    dist (hidden p z a) (hidden p z b)^2 =
      L^2 / 2 * ∑ i, ((a i : ℝ) - b i)^2 := by
  rw [dist_eq_norm, difference]
  apply zero_sum_metric h
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hs, sub_self]

noncomputable def Exact (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) (L : ℝ) : Prop :=
  ∀ a b : Fin d → ℕ, ∑ i, a i = T → ∑ i, b i = T →
    dist (hidden p z a) (hidden p z b)^2 =
      L^2 / 2 * ∑ i, ((a i : ℝ) - b i)^2

/-- Necessity also holds for the full metric. Testing one nonzero
budget and one balance vector is enough. -/
theorem exact_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (hL : 0 < L) :
    Exact p z T L ↔ EqualGaps (pair p) L := by
  constructor
  · intro he
    apply (regular_iff p z hT L).mp
    intro i j ne
    apply (sq_eq_sq₀ dist_nonneg (mul_pos (Nat.cast_pos.mpr hT) hL).le).mp
    have hsum : (∑ k, ((corner T i k : ℝ) - corner T j k)^2) = 2*(T:ℝ)^2 := by
      calc
        _ = ∑ k, ((if k = i then (T:ℝ)^2 else 0) + if k = j then (T:ℝ)^2 else 0) := by
          refine sum_congr rfl fun k _ => ?_
          by_cases a : k = i
          · subst k; simp [corner,ne]
          · by_cases b : k = j <;> simp [corner,a,b,ne.symm]
        _ = _ := by simp [sum_add_distrib, two_mul]
    unfold vertices
    rw [he _ _ (corner_sum T i) (corner_sum T j), hsum]
    ring
  · intro h a b ha hb
    exact lattice h z (ha.trans hb.symm)

/-- A single positive-budget corner test characterizes the full regular
simplex lattice metric across all reports, including budget zero. -/
theorem one_report_iff_all (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (hL : 0 < L) :
    EqualGaps (vertices p z T) (T * L) ↔
      ∀ (w : Fin d → ℤ) (m : ℕ), Exact p w m L := by
  rw [regular_iff p z hT L]
  constructor
  · intro h w m a b ha hb
    exact lattice h w (ha.trans hb.symm)
  · intro h
    exact (exact_iff p z hT hL).mp (h z T)

/-- The positive edge condition guarantees affine independence, so this
really gives a simplex with every labelled corner present. -/
theorem regular_simplex_iff (p : Mark d → E) (z : Fin d → ℤ) (hT : 0 < T) (hL : 0 < L) :
    (AffineIndependent ℝ (vertices p z T) ∧ EqualGaps (vertices p z T) (T * L)) ↔
      EqualGaps (pair p) L := by
  rw [simplex_iff p z hT, regular_iff p z hT L]
  exact ⟨And.right, fun h => ⟨independent hL h, h⟩⟩

/-! The same question without any symmetry assumption. -/
open scoped RealInnerProductSpace

/-- A zero-sum combination only needs the squared distance table.
The two terms containing single-point norms cancel separately. -/
theorem table_identity (q : Fin d → E) (w : Fin d → ℝ) (hw : ∑ i, w i = 0) :
    ∑ i, ∑ j, w i * w j * dist (q i) (q j)^2 = -2 * ‖∑ i, w i • q i‖^2 := by
  let v := ∑ i, w i • q i
  let c := ∑ i, w i * ‖q i‖^2
  have row (i : Fin d) :
      ∑ j, w i * w j * dist (q i) (q j)^2 =
        w i * c - 2 * (w i * ⟪q i, v⟫) := by
    calc
      _ = ∑ j, (w i * (w j * ‖q j‖^2) - 2 * (w i * (w j * ⟪q i, q j⟫)) +
          (w i * ‖q i‖^2) * w j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [dist_eq_norm, norm_sub_sq_real]
        ring
      _ = _ := by
        simp only [c, v, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, mul_zero,
          add_zero, inner_sum, real_inner_smul_right]
  calc
    _ = ∑ i, (w i * c - 2 * (w i * ⟪q i, v⟫)) := sum_congr rfl fun i _ => row i
    _ = -2 * ⟪v, v⟫ := by
      rw [sum_sub_distrib, ← sum_mul, hw, zero_mul, zero_sub, ← mul_sum, neg_mul]
      congr 3
      exact (show ⟪v, v⟫ = ∑ i, w i * ⟪q i, v⟫ from by
        dsimp [v]
        rw [sum_inner]
        simp only [real_inner_smul_left]).symm
    _ = _ := by rw [real_inner_self_eq_norm_sq]

/-- These coefficients are known once we know the two allocations. -/
theorem read_table (p : Mark d → E) (z : Fin d → ℤ) {a b : Fin d → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) :
    let w := fun i => (a i : ℝ) - b i
    ∑ i, ∑ j, w i * w j * dist (pair p i) (pair p j)^2 =
      -2 * dist (hidden p z a) (hidden p z b)^2 := by
  dsimp only
  rw [dist_eq_norm (hidden p z a), difference]
  apply table_identity
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hs, sub_self]

/-- Two lifts, even in different spaces, have identical labelled distances
within all reports iff their pair-sum distance tables coincide. -/
theorem same_metric_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Mark d → E) (q : Mark d → F) :
    (∀ (z : Fin d → ℤ) (a b : Fin d → ℕ), ∑ i, a i = ∑ i, b i →
      dist (hidden p z a) (hidden p z b) = dist (hidden q z a) (hidden q z b)) ↔
    ∀ i j, dist (pair p i) (pair p j) = dist (pair q i) (pair q j) := by
  constructor
  · intro h i j
    have he : dist (vertices p 0 1 i) (vertices p 0 1 j) =
        dist (vertices q 0 1 i) (vertices q 0 1 j) :=
      h 0 _ _ ((corner_sum 1 i).trans (corner_sum 1 j).symm)
    simpa only [vertex_distance, Nat.cast_one, one_mul] using he
  · intro h z a b hs
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0)
    rw [← read_table p z hs, ← read_table q z hs]
    simp only [h]

/-- Opposite adjustments to the two marks on each axis. -/
noncomputable def twist (p : Mark d → E) (v : Fin d → E) (j : Mark d) :=
  if j.2 then p j + v j.1 else p j - v j.1

omit [InnerProductSpace ℝ E] in
theorem twist_pair (p : Mark d → E) (v : Fin d → E) :
    pair (twist p v) = pair p := by
  funext i
  simp [pair, twist]

theorem twist_isometry (p : Mark d → E) (v : Fin d → E) (z : Fin d → ℤ)
    (a b : Fin d → ℕ) :
    dist (hidden (twist p v) z a) (hidden (twist p v) z b) =
      dist (hidden p z a) (hidden p z b) := by
  rw [dist_eq_norm, dist_eq_norm, difference, difference, twist_pair]

/-- A twist translates every point of the given report by exactly
the same vector. Different reports can translate differently. -/
theorem twist_translation (p : Mark d → E) (v : Fin d → E) (z : Fin d → ℤ)
    (a : Fin d → ℕ) :
    hidden (twist p v) z a = hidden p z a + ∑ i, (z i : ℝ) • v i := by
  rw [HiddenSimplex.hidden, HiddenSimplex.hidden, batch, batch,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi : (z i : ℝ) = ((z i).toNat : ℝ) - ((-z i).toNat : ℝ) := by
    exact_mod_cast (show z i = ((z i).toNat : ℤ) - ((-z i).toNat : ℤ) by omega)
  simp [HiddenSimplex.multiplicity, Diagonal.restore, twist, hi, smul_add,
    smul_sub, add_smul, sub_smul]
  abel

/-- At T = 0 the lattice test loses all information about pair gaps. -/
theorem zero_budget (p : Mark d → E) (z : Fin d → ℤ) (L : ℝ) : Exact p z 0 L := by
  intro a b ha hb
  have eq : a = b := by
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (a j)) |>.mp ha i
      (mem_univ _)).trans (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (b j))
        |>.mp hb i (mem_univ _)).symm
  subst b
  simp

/-! An explicit example with independent coordinates for the balances. -/
abbrev Room := EuclideanSpace ℝ (Mark 3)

noncomputable def center (i : Fin 3) : Room := EuclideanSpace.single (i,false) 1
noncomputable def arm (i : Fin 3) : Room := EuclideanSpace.single (i,true) ((i.val : ℝ) + 1)
noncomputable def skew : Mark 3 → Room := twist (fun j => center j.1) arm

theorem center_gaps : EqualGaps center (Real.sqrt 2) := by
  intro i j ne
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), dist_eq_norm, norm_sub_sq_real]
  simp [center, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, ne]
  norm_num

theorem skew_pairs : EqualGaps (pair skew) (2 * Real.sqrt 2) := by
  rw [skew, twist_pair]
  intro i j ne
  change dist (center i + center i) (center j + center j) = 2 * Real.sqrt 2
  rw [← two_smul ℝ, ← two_smul ℝ, dist_smul₀, center_gaps i j ne]
  norm_num

theorem skew_separation (i : Fin 3) :
    dist (skew (i,true)) (skew (i,false)) = 2 * ((i.val : ℝ) + 1) := by
  have e : skew (i,true) - skew (i,false) = (2:ℝ) • arm i := by
    simp [skew, twist, two_smul]
  rw [dist_eq_norm, e, norm_smul]
  norm_num [arm, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ i.val + 1)]

theorem skew_not_regular : ¬ ∃ r, EqualGaps skew r := by
  rintro ⟨r, h⟩
  have h0 := h (0,true) (0,false) (by decide)
  have h1 := h (1,true) (1,false) (by decide)
  rw [skew_separation] at h0 h1
  norm_num at h0 h1
  linarith

end PairSums

#print axioms PairSums.decompose
#print axioms PairSums.difference
#print axioms PairSums.vertex_formula
#print axioms PairSums.vertex_distance
#print axioms PairSums.hull_eq
#print axioms PairSums.simplex_iff
#print axioms PairSums.regular_iff
#print axioms PairSums.any_scale_iff
#print axioms PairSums.lattice
#print axioms PairSums.exact_iff
#print axioms PairSums.one_report_iff_all
#print axioms PairSums.regular_simplex_iff
#print axioms PairSums.table_identity
#print axioms PairSums.read_table
#print axioms PairSums.same_metric_iff
#print axioms PairSums.twist_pair
#print axioms PairSums.twist_isometry
#print axioms PairSums.twist_translation
#print axioms PairSums.zero_budget
#print axioms PairSums.center_gaps
#print axioms PairSums.skew_pairs
#print axioms PairSums.skew_separation
#print axioms PairSums.skew_not_regular

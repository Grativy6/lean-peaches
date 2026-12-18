import Diagonal

/-!
# Simplices all the way up

A signed mark has an axis and a sign. Lift the 2d marks to any
equal-gap configuration in a real inner product space. Compare two
sums of the same size, separating axis totals and signed balances.
On each fixed report the remaining metric is a scaled simplex lattice.
-/

noncomputable section
open Finset HistorySimplex
open scoped RealInnerProductSpace
namespace HiddenSimplex

variable {H E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℝ}

section Regular
variable [Fintype H] {p : H → E}

/-- The norm of a zero-sum combination of equidistant vertices depends
only on the common edge length and the squared weights. -/
theorem zero_sum_metric (hp : EqualGaps p r) (w : H → ℝ) (hw : ∑ i, w i = 0) :
    ‖∑ i, w i • p i‖^2 = r^2 / 2 * ∑ i, (w i)^2 := by
  classical
  let v := ∑ i, w i • p i
  let k := ∑ i, w i * ‖p i‖^2
  have coord (j : H) : ⟪v, p j⟫ = k / 2 + r^2 / 2 * w j := by
    have eq : -(w j * r^2) = k - 2 * ⟪v, p j⟫ := by
      calc
        _ = ∑ i, (w i * r^2 - if i = j then w i * r^2 else 0) := by
          rw [sum_sub_distrib, Fintype.sum_ite_eq', ← sum_mul, hw, zero_mul, zero_sub]
        _ = ∑ i, w i * dist (p i) (p j)^2 := by
          refine sum_congr rfl fun i _ => ?_
          by_cases h : i = j
          · subst i; simp
          · rw [hp i j h, if_neg h, sub_zero]
        _ = ∑ i, (w i * ‖p i‖^2 - 2 * (w i * ⟪p i, p j⟫) + w i * ‖p j‖^2) := by
          refine sum_congr rfl fun i _ => ?_
          rw [dist_eq_norm, norm_sub_sq_real]
          ring
        _ = _ := by
          simp only [k, v, sum_add_distrib, sum_sub_distrib, sum_inner,
            real_inner_smul_left, ← mul_sum, ← sum_mul, hw, zero_mul, add_zero]
    linarith
  calc
    _ = ⟪v, ∑ j, w j • p j⟫ := (real_inner_self_eq_norm_sq v).symm
    _ = ∑ j, (w j * (k/2) + r^2/2 * (w j)^2) := by
      rw [inner_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, coord]
      ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, hw, zero_mul, zero_add]

end Regular

abbrev Mark (d : ℕ) := Fin d × Bool
open Diagonal (Counts restore size balance visible Fiber)
variable {d : ℕ} {p : Mark d → E}

noncomputable def multiplicity (c : Counts d) (j : Mark d) : ℝ :=
  if j.2 then (c j.1).1 else (c j.1).2

noncomputable def total (c : Counts d) (i : Fin d) : ℝ := (c i).1 + ((c i).2 : ℝ)

noncomputable def batch (p : Mark d → E) (c : Counts d) : E :=
  ∑ j, multiplicity c j • p j

theorem mass (c : Counts d) : ∑ j, multiplicity c j = (size c : ℝ) := by
  simp [Fintype.sum_prod_type, multiplicity, size, add_comm]

/-- A Pythagorean split into axis totals and signed balances. -/
theorem split_metric (hp : EqualGaps p r) {a b : Counts d} (hs : size a = size b) :
    dist (batch p a) (batch p b)^2 =
      r^2 / 4 * ((∑ i, (total a i - total b i)^2) +
        ∑ i, ((balance a i : ℝ) - balance b i)^2) := by
  let w := fun j => multiplicity a j - multiplicity b j
  have hw : ∑ j, w j = 0 := by rw [sum_sub_distrib, mass, mass, hs, sub_self]
  rw [dist_eq_norm, batch, batch, ← sum_sub_distrib]
  simp_rw [← sub_smul]
  rw [zero_sum_metric hp w hw, Fintype.sum_prod_type, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [w, multiplicity, total, balance]
  ring

noncomputable def hidden (p : Mark d → E) (z : Fin d → ℤ) (a : Fin d → ℕ) : E :=
  batch p (restore z a)

/-- Hold the report fixed. The entire missing geometry is in the
integer allocations of the cancelling pairs. -/
theorem lattice_metric (hp : EqualGaps p r) (z : Fin d → ℤ) {a b : Fin d → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) :
    dist (hidden p z a) (hidden p z b)^2 =
      r^2 * ∑ i, ((a i : ℝ) - b i)^2 := by
  have sz : size (restore z a) = size (restore z b) := by
    rw [Diagonal.size_restore, Diagonal.size_restore, hs]
  rw [hidden, hidden, split_metric hp sz, Diagonal.balance_restore, Diagonal.balance_restore]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [total, restore]
  ring

/-- Every allowable number of axes admits an equal-gap lift. -/
theorem exists_lift (d : ℕ) (hr : 0 < r) :
    ∃ q : Mark d → Space (2*d-1), EqualGaps q r := by
  apply (fits_iff _ hr).mpr
  simp only [Mark, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- If no pairs cancel, there is a single allocation. -/
theorem no_pairs (z : Fin d → ℤ) : Nat.card (Fiber z (visible z)) = 1 := by
  simpa using Diagonal.fiber_card z 0

/-- Place all T pairs on one axis. -/
noncomputable def corner (T : ℕ) (i : Fin d) : Fin d → ℕ := fun k => if k = i then T else 0

theorem corner_sum (T : ℕ) (i : Fin d) : ∑ k, corner T i k = T := by
  simp [corner]

theorem corner_gaps (hr : 0 < r) (hp : EqualGaps p r) (z : Fin d → ℤ) (T : ℕ) :
    EqualGaps (fun i => hidden p z (corner T i)) (r*T*Real.sqrt 2) := by
  intro i j ne
  have hsum : (∑ k, ((corner T i k : ℝ) - corner T j k)^2) = 2*(T:ℝ)^2 := by
    calc
      _ = ∑ k, ((if k = i then (T:ℝ)^2 else 0) + if k = j then (T:ℝ)^2 else 0) := by
        refine sum_congr rfl fun k _ => ?_
        by_cases a : k = i
        · subst k; simp [corner,ne]
        · by_cases b : k = j <;> simp [corner,a,b,ne.symm]
      _ = _ := by simp [sum_add_distrib, two_mul]
  have hn := mul_nonneg (mul_nonneg hr.le (Nat.cast_nonneg T)) (Real.sqrt_nonneg 2)
  apply (sq_eq_sq₀ dist_nonneg hn).mp
  rw [lattice_metric hp z ((corner_sum T i).trans (corner_sum T j).symm), hsum,
    mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem lift_dimension (hr : 0 < r) (hp : EqualGaps p r) (hd : 0 < d) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = 2*d-1 := by
  apply (independent hr hp).finrank_vectorSpan
  simp only [Mark, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem vertex_dimension (hr : 0 < r) (hp : EqualGaps p r) (z : Fin d → ℤ)
    {T : ℕ} (hT : 0 < T) (hd : 0 < d) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (fun i => hidden p z (corner T i)))) = d-1 := by
  have pos : 0 < r*T*Real.sqrt 2 :=
    mul_pos (mul_pos hr (Nat.cast_pos.mpr hT)) (Real.sqrt_pos_of_pos (by norm_num))
  apply (independent pos (corner_gaps hr hp z T)).finrank_vectorSpan
  rw [Fintype.card_fin]; omega

/-- Every allocation is a barycentric combination of the corner allocations.
Written without division, so it also applies at zero. -/
theorem weights (a : Fin d → ℕ) {T : ℕ} (ha : ∑ i, a i = T) (k : Fin d) :
    (∑ i, a i * corner T i k) = (∑ i, a i) * a k := by
  rw [ha]
  simp [corner, mul_comm]

/-- Seventeen marks and one net mark in four directions. -/
theorem seventeen (z : Fin 4 → ℤ) (h : visible z = 1) :
    Nat.card (Fiber z 17) = 165 ∧ Nonempty (Fiber z 17 ↪ Fin (2^8)) ∧
      ¬ Nonempty (Fiber z 17 ↪ Fin (2^7)) := by
  have e : 17 = visible z + 2 * 8 := by omega
  rw [e, Diagonal.fiber_card, Diagonal.bits_iff, Diagonal.bits_iff]
  decide

/-! ## The six points at the middle of the edges -/

/-- Positive marks use pairs containing the first axis. Negative marks
use the complementary pair. -/
noncomputable def rim (m : Mark 3) : Fin 4 → ℕ :=
  let a := corner 1 m.1
  Fin.cons (if m.2 then 1 else 0)
    (fun i => if m.2 then a i else 1 - a i)

theorem rim_sum (m : Mark 3) : ∑ i, rim m i = 2 := by
  rcases m with ⟨i,b⟩
  fin_cases i <;> cases b <;> decide

/-- Canonical vertices of the octahedron. -/
noncomputable def axis (m : Mark 3) : Space 3 :=
  EuclideanSpace.single m.1 (if m.2 then (1:ℝ) else -1)

noncomputable def signedCoord (m : Mark 3) (i : Fin 3) : ℤ :=
  if i = m.1 then (if m.2 then 1 else -1) else 0

theorem axis_coord (m : Mark 3) (i : Fin 3) : axis m i = (signedCoord m i : ℝ) := by
  simp [axis, EuclideanSpace.single_apply, signedCoord]

theorem integer_table : ∀ m n : Mark 3,
    (∑ k, ((rim m k : ℤ) - rim n k)^2) = ∑ i, (signedCoord m i - signedCoord n i)^2 := by
  decide

theorem octahedron_table (m n : Mark 3) :
    (∑ k, ((rim m k : ℝ) - rim n k)^2) = dist (axis m) (axis n)^2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  have h := congrArg (fun x : ℤ => (x : ℝ)) (integer_table m n)
  push_cast at h
  simpa [axis_coord, Real.norm_eq_abs, sq_abs] using h

theorem octahedron {p : Mark 4 → E} (hr : 0 < r) (hp : EqualGaps p r) (z : Fin 4 → ℤ)
    (m n : Mark 3) :
    dist (hidden p z (rim m)) (hidden p z (rim n)) = r * dist (axis m) (axis n) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg)).mp
  rw [lattice_metric hp z ((rim_sum m).trans (rim_sum n).symm), octahedron_table, mul_pow]

theorem midpoint_table : ∀ m : Mark 3, ∃ i j : Fin 4, i ≠ j ∧
    ∀ k, 2 * rim m k = corner 2 i k + corner 2 j k := by
  decide

theorem at_two (a : Fin 4 → ℕ) (ha : ∑ i, a i = 2) :
    (∃ i, a = corner 2 i) ∨ (∃ m, a = rim m) := by
  have all : ∀ b : Fin 4 → Fin 3, ∑ i, (b i).val = 2 →
      (∃ i, ∀ k, (b k).val = corner 2 i k) ∨
      (∃ m, ∀ k, (b k).val = rim m k) := by decide
  let b := fun i => (⟨a i, by
    have h := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega⟩ : Fin 3)
  rcases all b ha with ⟨i,hi⟩ | ⟨m,hm⟩
  · exact Or.inl ⟨i, funext hi⟩
  · exact Or.inr ⟨m, funext hm⟩

/-- The same corner weights work on the actual sums in E. -/
theorem barycentric (p : Mark d → E) (z : Fin d → ℤ)
    {a : Fin d → ℕ} {T : ℕ} (ha : ∑ i, a i = T) :
    (∑ i, (a i : ℝ) • hidden p z (corner T i)) = (T : ℝ) • hidden p z a := by
  have massT : ∑ i, (a i : ℝ) = T := by exact_mod_cast ha
  have hw (j : Fin d) : (∑ i, (a i : ℝ) * (corner T i j : ℝ)) = (T : ℝ) * a j := by
    have h := weights a ha j
    rw [ha] at h
    exact_mod_cast h
  simp only [hidden, batch, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_smul]
  congr 1
  rcases j with ⟨k,b⟩
  cases b <;> simp [multiplicity, restore, mul_add, sum_add_distrib, ← sum_mul, massT, hw]

/-- Every one of the six marks lands at an actual edge midpoint in E. -/
theorem edge_midpoint (p : Mark 4 → E) (z : Fin 4 → ℤ) (m : Mark 3) :
    ∃ i j : Fin 4, i ≠ j ∧ (2 : ℝ) • hidden p z (rim m) =
      hidden p z (corner 2 i) + hidden p z (corner 2 j) := by
  obtain ⟨i,j,ne,h⟩ := midpoint_table m
  refine ⟨i,j,ne,?_⟩
  have coeff (k : Fin 4) : (rim m k : ℝ) =
      (if k = i then (1:ℝ) else 0) + (if k = j then (1:ℝ) else 0) := by
    have e := h k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp only [corner, hi, hj, ne, ne.symm, if_true, if_false] at e ⊢ <;>
      norm_cast <;> omega
  have hc := barycentric p z (rim_sum m)
  rw [Nat.cast_ofNat] at hc
  rw [← hc]
  simp [coeff, add_smul, sum_add_distrib, ite_smul]

/-- The whole lattice has the dimension of its corners. -/
noncomputable def cloud (p : Mark d → E) (z : Fin d → ℤ) (T : ℕ) : Set E :=
  {x | ∃ a : Fin d → ℕ, ∑ i, a i = T ∧ hidden p z a = x}

theorem cloud_dimension (hr : 0 < r) (hp : EqualGaps p r) (z : Fin d → ℤ)
    {T : ℕ} (hT : 0 < T) (hd : 0 < d) :
    Module.finrank ℝ (vectorSpan ℝ (cloud p z T)) = d-1 := by
  let v := fun i => hidden p z (corner T i)
  let W := vectorSpan ℝ (Set.range v)
  have sub : Set.range v ⊆ cloud p z T := by
    rintro _ ⟨i,rfl⟩
    exact ⟨corner T i, corner_sum T i, rfl⟩
  have span : vectorSpan ℝ (cloud p z T) = W := by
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
  rw [span]
  exact vertex_dimension hr hp z hT hd

theorem unique_allocation (hr : 0 < r) (hp : EqualGaps p r) (z : Fin d → ℤ)
    {a b : Fin d → ℕ} (hs : ∑ i, a i = ∑ i, b i)
    (he : hidden p z a = hidden p z b) : a = b := by
  have m := lattice_metric hp z hs
  rw [he, dist_self, zero_pow (by decide : 2 ≠ 0)] at m
  have h := (mul_eq_zero.mp m.symm).resolve_left (pow_ne_zero 2 hr.ne')
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((a i : ℝ) - b i))).mp h
  funext i
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp (hz i (mem_univ i))))

/-- Fixing the first axis allocation leaves exactly an old layer. -/
noncomputable def layer (s : ℕ) (a : Fin d → ℕ) : Fin (d+1) → ℕ := Fin.cons s a

theorem layer_sum (s : ℕ) (a : Fin d → ℕ) :
    ∑ i, layer s a i = s + ∑ i, a i := by
  simp [layer, Fin.sum_univ_succ]

theorem layer_metric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q : Mark (d+1) → F} (hp : EqualGaps p r) (hq : EqualGaps q r)
    (z : Fin d → ℤ) (y : Fin (d+1) → ℤ) (s : ℕ) {a b : Fin d → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) :
    dist (hidden q y (layer s a)) (hidden q y (layer s b)) =
      dist (hidden p z a) (hidden p z b) := by
  have hq' : ∑ i, layer s a i = ∑ i, layer s b i := by
    rw [layer_sum, layer_sum, hs]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [lattice_metric hq y hq', lattice_metric hp z hs, Fin.sum_univ_succ]
  simp [layer]

theorem count_at_eight (d : ℕ) (z : Fin d → ℤ) (h : visible z = 1) :
    Nat.card (Fiber z 17) = (d + 7).choose 8 := by
  have e : 17 = visible z + 2 * 8 := by omega
  rw [e, Diagonal.fiber_card, show d+8-1 = d+7 by omega]

theorem counts :
    (1+7).choose 8 = 1 ∧ (2+7).choose 8 = 9 ∧ (3+7).choose 8 = 45 ∧
    (4+7).choose 8 = 165 ∧ (5+7).choose 8 = 495 ∧ (6+7).choose 8 = 1287 ∧
    (17+7).choose 8 = 735471 := by
  norm_num [Nat.choose]

end HiddenSimplex

#print axioms HiddenSimplex.zero_sum_metric
#print axioms HiddenSimplex.mass
#print axioms HiddenSimplex.split_metric
#print axioms HiddenSimplex.lattice_metric
#print axioms HiddenSimplex.exists_lift
#print axioms HiddenSimplex.no_pairs
#print axioms HiddenSimplex.corner_sum
#print axioms HiddenSimplex.corner_gaps
#print axioms HiddenSimplex.lift_dimension
#print axioms HiddenSimplex.vertex_dimension
#print axioms HiddenSimplex.weights
#print axioms HiddenSimplex.seventeen
#print axioms HiddenSimplex.rim_sum
#print axioms HiddenSimplex.axis_coord
#print axioms HiddenSimplex.integer_table
#print axioms HiddenSimplex.octahedron_table
#print axioms HiddenSimplex.octahedron
#print axioms HiddenSimplex.midpoint_table
#print axioms HiddenSimplex.at_two
#print axioms HiddenSimplex.barycentric
#print axioms HiddenSimplex.edge_midpoint
#print axioms HiddenSimplex.cloud_dimension
#print axioms HiddenSimplex.unique_allocation
#print axioms HiddenSimplex.layer_sum
#print axioms HiddenSimplex.layer_metric
#print axioms HiddenSimplex.count_at_eight
#print axioms HiddenSimplex.counts

import PairSums
import Mathlib.Tactic.FinCases

/-!
# Seven distances for one known erasure

One fixed measurement is the ordinary distance between two allocations
in the same report. Different measurements may use different reports.
We keep all labels and require recovery for every real inner product lift.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex PairSums
namespace GeometricParity

abbrev Table := Fin 6 → ℝ
abbrev Allocation := Fin 4 → ℕ

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared pair-sum distances in the order AB AC AD BC BD CD. -/
noncomputable def edges (p : Mark 4 → E) : Table :=
  let d := fun i j => dist (pair p i) (pair p j) ^ 2
  ![d 0 1, d 0 2, d 0 3, d 1 2, d 1 3, d 2 3]

/-- A preselected pair of labelled allocations and their common balance. -/
structure Probe where
  z : Fin 4 → ℤ
  a : Allocation
  b : Allocation
  same : ∑ i, a i = ∑ i, b i

noncomputable def measure (r : Probe) (p : Mark 4 → E) : ℝ :=
  dist (hidden p r.z r.a) (hidden p r.z r.b)

/-- The linear functional for a squared reading. -/
noncomputable def row (r : Probe) : Table →ₗ[ℝ] ℝ :=
  let w := fun i => (r.a i : ℝ) - r.b i
  { toFun := fun x =>
      -(w 0 * w 1) * x 0 - w 0 * w 2 * x 1 - w 0 * w 3 * x 2 -
        w 1 * w 2 * x 3 - w 1 * w 3 * x 4 - w 2 * w 3 * x 5
    map_add' := by intros; simp only [Pi.add_apply]; ring
    map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

theorem measurement_sq (r : Probe) (p : Mark 4 → E) :
    measure r p ^ 2 = row r (edges p) := by
  have h := read_table p r.z r.same
  simp only [Fin.sum_univ_four, dist_self, dist_comm (pair p 1) (pair p 0),
    dist_comm (pair p 2) (pair p 0), dist_comm (pair p 3) (pair p 0),
    dist_comm (pair p 2) (pair p 1), dist_comm (pair p 3) (pair p 1),
    dist_comm (pair p 3) (pair p 2)] at h
  simp [measure, row, edges]
  linarith only [h]

/-- Recovering the six entries means recovering the entire hidden metric. -/
theorem edges_iff (p : Mark 4 → E) (q : Mark 4 → F) :
    edges p = edges q ↔ ∀ r : Probe, measure r p = measure r q := by
  constructor
  · intro h r
    apply (sq_eq_sq₀ (show 0 ≤ measure r p from dist_nonneg)
      (show 0 ≤ measure r q from dist_nonneg)).mp
    rw [measurement_sq, measurement_sq, h]
  · intro h
    have gaps := (same_metric_iff p q).mp (fun z a b hs => h ⟨z,a,b,hs⟩)
    simp only [edges, gaps]

/-- Only the location of the erasure is supplied. The decoder may be arbitrary. -/
noncomputable def Survives {n : ℕ} (s : Fin n → Probe) : Prop :=
  ∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (p : Mark 4 → X) (q : Mark 4 → Y) (lost : Finset (Fin n)), lost.card ≤ 1 →
    (∀ i, i ∉ lost → measure (s i) p = measure (s i) q) →
    ∀ r : Probe, measure r p = measure r q

/-! ## Six independent parameters, all realized in Euclidean space -/

/-- Each coordinate separates a subset of ABC from its complement.
The six subsets, in order, are A, B, C, AB, AC, BC. D is the origin. -/
noncomputable def cuts : Table →ₗ[ℝ] Table where
  toFun t := ![t 0 + t 1 + t 4 + t 5, t 0 + t 2 + t 3 + t 5, t 0 + t 3 + t 4,
               t 1 + t 2 + t 3 + t 4, t 1 + t 3 + t 5, t 2 + t 4 + t 5]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp <;> ring

theorem cuts_injective : Function.Injective cuts := by
  intro x y h
  have key (i : Fin 6) := congrFun h i
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  have h3 := key 3
  have h4 := key 4
  have h5 := key 5
  simp [cuts] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> simp <;> linarith only [h0, h1, h2, h3, h4, h5]

noncomputable def points (t : Table) : Fin 4 → Space 6 :=
  let v := fun i => Real.sqrt (t i)
  let mk := (WithLp.equiv 2 Table).symm
  ![mk ![v 0, 0, 0, v 3, v 4, 0],
    mk ![0, v 1, 0, v 3, 0, v 5],
    mk ![0, 0, v 2, 0, v 4, v 5],
    mk ![0, 0, 0, 0, 0, 0]]

noncomputable def liftCuts (t : Table) (m : Mark 4) : Space 6 :=
  if m.2 then points t m.1 else 0

private theorem gap_sq (x y : Space 6) :
    dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.dist_eq, sq_abs]

/-- Avoid treating six arbitrary real numbers as Euclidean squared distances. -/
theorem realize (t : Table) (ht : ∀ i, 0 ≤ t i) :
    edges (liftCuts t) = cuts t := by
  funext i
  fin_cases i <;>
    simp [edges, pair, liftCuts, points, cuts, gap_sq, Fin.sum_univ_succ,
      Real.sq_sqrt (ht _)] <;> ring

/-- Even without erasures, any fixed family determining every hidden metric
needs at least six members. No linearity of a reconstruction is assumed. -/
theorem six_needed {ι : Type} [Fintype ι] (s : ι → Probe)
    (h : ∀ p q : Mark 4 → Space 6,
      (∀ i, measure (s i) p = measure (s i) q) → edges p = edges q) :
    6 ≤ Fintype.card ι := by
  let L : Table →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (row (s i)).comp cuts
  have inj : Function.Injective L := by
    intro x y eq
    -- Translate both inputs into the positive orthant, preserving equality.
    let u : Table := fun i => |x i| + |y i| + 1
    have hx : ∀ i, 0 ≤ (x + u) i := by
      intro i
      change 0 ≤ x i + (|x i| + |y i| + 1)
      linarith [neg_le_abs (x i), abs_nonneg (y i)]
    have hy : ∀ i, 0 ≤ (y + u) i := by
      intro i
      change 0 ≤ y i + (|x i| + |y i| + 1)
      linarith [neg_le_abs (y i), abs_nonneg (x i)]
    have eq' : L (x + u) = L (y + u) := by rw [map_add, map_add, eq]
    apply add_right_cancel (b := u)
    apply cuts_injective
    rw [← realize _ hx, ← realize _ hy]
    apply h
    intro i
    apply (sq_eq_sq₀ (show 0 ≤ measure _ _ from dist_nonneg)
      (show 0 ≤ measure _ _ from dist_nonneg)).mp
    rw [measurement_sq, measurement_sq, realize _ hx, realize _ hy]
    exact congrFun eq' i
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective inj

/-- Erase the first reading of an arbitrary packet. Even the surviving
probes may have been chosen from different reports and different budgets. -/
theorem seven_needed {n : ℕ} (s : Fin n → Probe) (h : Survives s) : 7 ≤ n := by
  cases n with
  | zero =>
    have bad := six_needed s (by
      intro p q eq
      apply (edges_iff p q).mpr
      exact h p q ∅ (by simp) (fun i _ => eq i))
    simp at bad
  | succ n =>
    have bound := six_needed (fun i : Fin n => s i.succ) (by
      intro p q eq
      apply (edges_iff p q).mpr
      apply h p q {0} (by simp)
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact fun _ => eq j)
    rw [Fintype.card_fin] at bound
    exact Nat.succ_le_succ bound

/-! ## A seven-reading packet, all from the same report -/

/-- Two split allocations can be placed on top of any common allocation k. -/
noncomputable def compareSplits (z : Fin 4 → ℤ) (k a b : Allocation)
    (ha : ∑ i, a i = 2) (hb : ∑ i, b i = 2) : Probe :=
  ⟨z, a + k, b + k, by simp only [Pi.add_apply, sum_add_distrib, ha, hb]⟩

noncomputable def seven (z : Fin 4 → ℤ) (k : Allocation) : Fin 7 → Probe :=
  let ab := ![1,1,0,0]
  let ac := ![1,0,1,0]
  let ad := ![1,0,0,1]
  let bc := ![0,1,1,0]
  let bd := ![0,1,0,1]
  let cd := ![0,0,1,1]
  ![compareSplits z k ac bc (by decide) (by decide),
    compareSplits z k ab bc (by decide) (by decide),
    compareSplits z k ac cd (by decide) (by decide),
    compareSplits z k bd cd (by decide) (by decide),
    compareSplits z k ab ad (by decide) (by decide),
    compareSplits z k bc bd (by decide) (by decide),
    compareSplits z k ab cd (by decide) (by decide)]

variable (z : Fin 4 → ℤ) (k : Allocation)

theorem one_report (i : Fin 7) :
    (seven z k i).z = z ∧ (∑ j, (seven z k i).a j) = 2 + ∑ j, k j := by
  have atLayer (a b : Allocation) (ha : ∑ j, a j = 2) (hb : ∑ j, b j = 2) :
      (compareSplits z k a b ha hb).z = z ∧
      (∑ j, (compareSplits z k a b ha hb).a j) = 2 + ∑ j, k j := by
    simp only [compareSplits, Pi.add_apply, sum_add_distrib, ha, and_self]
  fin_cases i <;> simp [seven] <;> apply atLayer

/-- First the six entries, then the squared AB-to-CD distance. -/
noncomputable def encode (x : Table) : Fin 7 → ℝ :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 1 + x 2 + x 3 + x 4 - x 0 - x 5]

theorem seven_rows (x : Table) (i : Fin 7) :
    row (seven z k i) x = encode x i := by
  fin_cases i <;> simp [row, seven, compareSplits, encode]
  ring

theorem geometric_check (p : Mark 4 → E) (i : Fin 7) :
    measure (seven z k i) p ^ 2 = encode (edges p) i := by
  rw [measurement_sq, seven_rows]

/-- The parity equation has no zero coefficient. -/
noncomputable def sign : Fin 7 → ℝ := ![1, -1, -1, -1, -1, 1, 1]

theorem parity (x : Table) : ∑ i, sign i * encode x i = 0 := by
  simp [Fin.sum_univ_succ, sign, encode]
  ring

/-- Return the missing squared value. The supplied entry at i is never read. -/
noncomputable def repair (i : Fin 7) (received : Fin 7 → ℝ) : ℝ :=
  -sign i * ∑ j ∈ univ.erase i, sign j * received j

theorem repair_correct (x : Table) (i : Fin 7) (received : Fin 7 → ℝ)
    (h : ∀ j, j ≠ i → received j = encode x j) :
    repair i received = encode x i := by
  have hs : sign i ^ 2 = 1 := by fin_cases i <;> norm_num [sign]
  have eq : (∑ j ∈ univ.erase i, sign j * received j) =
      ∑ j ∈ univ.erase i, sign j * encode x j :=
    sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  rw [repair, eq, sum_erase_eq_sub (mem_univ i), parity, zero_sub,
    neg_mul_neg, ← mul_assoc, ← sq, hs, one_mul]

theorem repair_distance (p : Mark 4 → E) (i : Fin 7) (received : Fin 7 → ℝ)
    (h : ∀ j, j ≠ i → received j = measure (seven z k j) p) :
    Real.sqrt (repair i (fun j => received j ^ 2)) = measure (seven z k i) p := by
  rw [repair_correct (edges p) i _ (fun j hj => by rw [h j hj, geometric_check]),
    ← geometric_check z k p i, Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

/-- Repair one erasure, keep the first six squares, and answer any new probe. -/
noncomputable def decode (i : Fin 7) (received : Fin 7 → ℝ) (r : Probe) : ℝ :=
  let sqs := fun j => received j ^ 2
  let x : Table := fun j =>
    if j.castSucc = i then repair i sqs else sqs j.castSucc
  Real.sqrt (row r x)

theorem decode_correct (p : Mark 4 → E) (i : Fin 7) (received : Fin 7 → ℝ)
    (h : ∀ j, j ≠ i → received j = measure (seven z k j) p) (r : Probe) :
    decode i received r = measure r p := by
  let sqs := fun j => received j ^ 2
  have hs (j : Fin 7) (hj : j ≠ i) : sqs j = encode (edges p) j := by
    dsimp only [sqs]
    rw [h j hj, geometric_check]
  have table : (fun j : Fin 6 =>
      if j.castSucc = i then repair i sqs else sqs j.castSucc) = edges p := by
    funext j
    have get : encode (edges p) j.castSucc = edges p j := by fin_cases j <;> rfl
    by_cases hj : j.castSucc = i
    · rw [if_pos hj, repair_correct _ _ _ hs, ← hj, get]
    · rw [if_neg hj, hs _ hj, get]
  change Real.sqrt (row r (fun j : Fin 6 =>
    if j.castSucc = i then repair i sqs else sqs j.castSucc)) = _
  rw [table, ← measurement_sq, Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

theorem any_six (x y : Table) (lost : Finset (Fin 7)) (small : lost.card ≤ 1)
    (h : ∀ i, i ∉ lost → encode x i = encode y i) : x = y := by
  have full : encode x = encode y := by
    funext i
    by_cases hi : i ∈ lost
    · have hk (j : Fin 7) (hj : j ≠ i) : encode x j = encode y j :=
        h j fun hj' => hj (card_le_one.mp small j hj' i hi)
      exact (repair_correct x i (encode x) (fun _ _ => rfl)).symm.trans
        (repair_correct y i (encode x) hk)
    · exact h i hi
  funext i
  have he := congrFun full (Fin.castSucc i)
  fin_cases i <;> exact he

theorem seven_suffice : Survives (seven z k) := by
  intro X Y _ _ _ _ p q lost small h
  apply (edges_iff p q).mp
  apply any_six _ _ lost small
  intro i hi
  rw [← geometric_check z k p i, ← geometric_check z k q i, h i hi]

/-- The optimum over all fixed, labelled, within-report distance probes. -/
theorem optimum : IsLeast {n : ℕ | ∃ s : Fin n → Probe, Survives s} 7 := by
  refine ⟨⟨seven 0 0, seven_suffice 0 0⟩, ?_⟩
  rintro n ⟨s, hs⟩
  exact seven_needed s hs

/-- For longer packets the extra readings may simply repeat. -/
theorem exists_iff (n : ℕ) : (∃ s : Fin n → Probe, Survives s) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨s, hs⟩
    exact seven_needed s hs
  · intro hn
    let take : Fin 7 → Fin n := Fin.castLE hn
    let s : Fin n → Probe := fun i => seven 0 0 (if h : i.val < 7 then ⟨i.val,h⟩ else 0)
    have keep (i : Fin 7) : s (take i) = seven 0 0 i := by
      simp [s, take, i.isLt]
    refine ⟨s, ?_⟩
    intro X Y _ _ _ _ p q lost small agree
    let missing := univ.filter fun i => take i ∈ lost
    have hm : missing.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have e := card_le_one.mp small _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      exact Fin.ext (congrArg (@Fin.val n) e)
    apply seven_suffice 0 0 p q missing hm
    intro i hi
    rw [← keep i]
    exact agree _ fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)

end GeometricParity

#print axioms GeometricParity.measurement_sq
#print axioms GeometricParity.edges_iff
#print axioms GeometricParity.cuts_injective
#print axioms GeometricParity.realize
#print axioms GeometricParity.six_needed
#print axioms GeometricParity.seven_needed
#print axioms GeometricParity.one_report
#print axioms GeometricParity.seven_rows
#print axioms GeometricParity.geometric_check
#print axioms GeometricParity.parity
#print axioms GeometricParity.repair_correct
#print axioms GeometricParity.repair_distance
#print axioms GeometricParity.decode_correct
#print axioms GeometricParity.any_six
#print axioms GeometricParity.seven_suffice
#print axioms GeometricParity.optimum
#print axioms GeometricParity.exists_iff

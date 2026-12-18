import GeometricParity

/-!
# Eight distances, one unknown error

The comparisons and their labels stay fixed. At most one received real number
can differ from the corresponding true distance. The decoder sees only the
received values and the requested comparison, never an error location.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex GeometricParity
namespace OneLie

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No two distinct positions have changed. Includes the unaltered case. -/
def OneError {n : ℕ} (s : Fin n → Probe) (p : Mark 4 → E) (y : Fin n → ℝ) : Prop :=
  ∀ i j, y i ≠ measure (s i) p → y j ≠ measure (s j) p → i = j

/-- One decoder for every lift and every possible substitution. It also
recovers each transmitted reading by taking that probe as the query. -/
def Corrects {n : ℕ} (s : Fin n → Probe) : Prop :=
  ∃ read : (Fin n → ℝ) → Probe → ℝ,
    ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (p : Mark 4 → X) (y : Fin n → ℝ), OneError s p y →
      ∀ r : Probe, read y r = measure r p

/-! ## Lower bound by deleting one reading -/

/-- If the tail loses a known slot, splice two candidate truths together.
Take the head from p and the tail from q. Each sees at most one error. -/
theorem tail_survives {n : ℕ} (s : Fin (n+1) → Probe) (h : Corrects s) :
    Survives (fun i : Fin n => s i.succ) := by
  obtain ⟨read, good⟩ := h
  intro X Y _ _ _ _ p q lost small agree
  let y : Fin (n+1) → ℝ := Fin.cases (measure (s 0) p) (fun i => measure (s i.succ) q)
  have hp : OneError s p y := by
    intro i j hi hj
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ a =>
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ b =>
        apply congrArg Fin.succ
        exact card_le_one.mp small a (by
          by_contra ha
          exact hi (agree a ha).symm) b (by
          by_contra hb
          exact hj (agree b hb).symm)
  have hq : OneError s q y := by
    intro i j hi hj
    cases i using Fin.cases with
    | succ a => exact (hi rfl).elim
    | zero =>
      cases j using Fin.cases with
      | succ b => exact (hj rfl).elim
      | zero => rfl
  intro r
  exact (good p y hp r).symm.trans (good q y hq r)

theorem eight_needed {n : ℕ} (s : Fin n → Probe) (h : Corrects s) : 8 ≤ n := by
  cases n with
  | zero =>
    obtain ⟨read, good⟩ := h
    have impossible : Survives s := by
      intro X Y _ _ _ _ p q _ _ _ r
      have empty (i : Fin 0) := Fin.elim0 (α := False) i
      exact (good p 0 (fun i => (empty i).elim) r).symm.trans
        (good q 0 (fun i => (empty i).elim) r)
    exact (by simpa using seven_needed s impossible : False).elim
  | succ n => exact Nat.succ_le_succ (seven_needed _ (tail_survives s h))

/-! ## One additional comparison, in the same report as the other seven -/

abbrev Packet := Fin 8 → ℝ

variable (z : Fin 4 → ℤ) (k : Allocation)

/-- ABBD versus CCCC, with arbitrary common parking k. -/
noncomputable def extra : Probe :=
  ⟨z, k + ![1,2,0,1], k + ![0,0,4,0], by
    simp only [Pi.add_apply, sum_add_distrib]
    congr 1⟩

/-- Leave two extra pairs on A for the original seven comparisons. -/
noncomputable def park : Allocation := k + ![2,0,0,0]

noncomputable def eight : Fin 8 → Probe :=
  Fin.snoc (α := fun _ => Probe) (seven z (park k)) (extra z k)

theorem one_layer (i : Fin 8) :
    (eight z k i).z = z ∧ ∑ j, (eight z k i).a j = 4 + ∑ j, k j := by
  cases i using Fin.lastCases with
  | last =>
    rw [eight, Fin.snoc_last]
    simp only [extra, Pi.add_apply, sum_add_distrib]
    rw [show (∑ j : Fin 4, (![1,2,0,1] : Allocation) j) = 4 by decide, add_comm]
    exact ⟨trivial,rfl⟩
  | cast j =>
    rw [eight, Fin.snoc_castSucc]
    obtain ⟨hz,hs⟩ := one_report z (park k) j
    refine ⟨hz, ?_⟩
    rw [hs]
    simp only [park, Pi.add_apply, sum_add_distrib]
    rw [show (∑ i : Fin 4, (![2,0,0,0] : Allocation) i) = 2 by decide]
    omega

noncomputable def lastSquare (x : Table) : ℝ :=
  -2*x 0 + 4*x 1 - x 2 + 8*x 3 - 2*x 4 + 4*x 5

noncomputable def word (x : Table) : Packet :=
  Fin.snoc (α := fun _ => ℝ) (encode x) (lastSquare x)

theorem extra_row (x : Table) : row (extra z k) x = lastSquare x := by
  simp [extra, row, lastSquare]
  ring_nf
  simp

theorem eight_rows (p : Mark 4 → E) (i : Fin 8) :
    measure (eight z k i) p ^ 2 = word (edges p) i := by
  cases i using Fin.lastCases with
  | last => rw [eight, word, Fin.snoc_last, Fin.snoc_last, measurement_sq, extra_row]
  | cast j => rw [eight, word, Fin.snoc_castSucc, Fin.snoc_castSucc, geometric_check]

/-! ## Two checks. Each slot has a different direction in the check plane. -/

noncomputable def H : Packet := ![1,-1,-1,-1,-1,1,1,0]
noncomputable def K : Packet := ![2,-4,1,-8,2,-4,0,1]

noncomputable def check (c y : Packet) : ℝ := ∑ i, c i * y i

theorem checks_zero (x : Table) : check H (word x) = 0 ∧ check K (word x) = 0 := by
  unfold check word
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := 7) (fun i =>
    K i * Fin.snoc (α := fun _ => ℝ) (encode x) (lastSquare x) i)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  constructor <;> simp [Fin.sum_univ_succ, H, K, Fin.last, encode, lastSquare] <;> ring

/-- No two columns are proportional. No division, even at the vertical column. -/
theorem directions (i j : Fin 8) (h : i ≠ j) : H i * K j ≠ K i * H j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [H, K]

theorem syndrome (c u v : Packet) (b : Fin 8) (hc : check c u = 0)
    (h : ∀ j, j ≠ b → v j = u j) :
    check c v = c b * (v b - u b) := by
  calc
    check c v = check c v - check c u := by rw [hc, sub_zero]
    _ = ∑ i, (c i * v i - c i * u i) := (sum_sub_distrib).symm
    _ = _ := by
      rw [sum_eq_single b _ (by simp), mul_sub]
      intro i _ hi
      rw [h i hi, sub_self]

/-- A generic two-check decoder. Test collinearity by cross multiplication.
When the syndrome vanishes, every subtraction is zero. -/
noncomputable def amended (c d v : Packet) (i : Fin 8) : ℝ :=
  let r := check c v
  let s := check d v
  if c i * s = d i * r then
    v i - (if c i = 0 then s / d i else r / c i)
  else v i

theorem amend_correct (c d u v : Packet) (b : Fin 8)
    (sep : ∀ i j, i ≠ j → c i * d j ≠ d i * c j)
    (zero : check c u = 0 ∧ check d u = 0)
    (h : ∀ j, j ≠ b → v j = u j) : amended c d v = u := by
  have hr := syndrome c _ v b zero.1 h
  have hs := syndrome d _ v b zero.2 h
  have nz (hc : c b = 0) : d b ≠ 0 := by
    intro hd
    have collision (i : Fin 8) : b = i := by
      by_contra ne
      exact sep b i ne (by simp [hc, hd])
    exact absurd ((collision 0).symm.trans (collision 1)) (by decide)
  funext i
  unfold amended
  dsimp only
  rw [hr, hs, ← mul_assoc (c i), ← mul_assoc (d i)]
  by_cases hi : i = b
  · subst i
    rw [mul_comm (d b) (c b), if_pos rfl]
    by_cases hc : c b = 0
    · rw [if_pos hc, mul_div_cancel_left₀ _ (nz hc), sub_sub_cancel]
    · rw [if_neg hc, mul_div_cancel_left₀ _ hc, sub_sub_cancel]
  · by_cases same : v b = u b
    · simp [same, h i hi]
    · rw [if_neg (mul_right_cancel₀ (sub_ne_zero.mpr same) |>.mt (sep i b hi))]
      exact h i hi

theorem square_recovery (s : Fin 8 → Probe) (p : Mark 4 → E)
    (y : Packet) (h : OneError s p y)
    (c d u : Packet) (sep : ∀ i j, i ≠ j → c i * d j ≠ d i * c j)
    (zero : check c u = 0 ∧ check d u = 0) (hu : ∀ i, measure (s i) p ^ 2 = u i) :
    amended c d (fun i => y i ^ 2) = u := by
  have pos : ∃ b : Fin 8, ∀ i, i ≠ b → y i = measure (s i) p := by
    by_cases bad : ∃ b, y b ≠ measure (s b) p
    · obtain ⟨b, hb⟩ := bad
      exact ⟨b, fun i hi => Classical.byContradiction fun he => hi (h i b he hb)⟩
    · push_neg at bad
      exact ⟨0, fun i _ => bad i⟩
  obtain ⟨b,hb⟩ := pos
  apply amend_correct _ _ _ _ b sep zero
  intro i hi
  rw [hb i hi, hu]

/-! ## From received distances to a location, a replacement, and any new distance -/

noncomputable def fixedSquares (y : Packet) : Packet := amended H K (fun i => y i ^ 2)

noncomputable def corrected (y : Packet) (i : Fin 8) : ℝ := Real.sqrt (fixedSquares y i)

/-- Compare the original signed input with the reconstructed nonnegative
distance. Even replacing d by -d is detected when d is positive. -/
noncomputable def flags (y : Packet) : Finset (Fin 8) :=
  univ.filter fun i => y i ≠ corrected y i

noncomputable def answer (y : Packet) (r : Probe) : ℝ :=
  Real.sqrt (row r (fun j => fixedSquares y j.castSucc.castSucc))

theorem fixed_squares (p : Mark 4 → E) (y : Packet) (h : OneError (eight z k) p y) :
    fixedSquares y = word (edges p) := by
  exact square_recovery _ p y h H K _ directions (checks_zero _) (eight_rows z k p)

theorem corrected_packet (p : Mark 4 → E) (y : Packet) (h : OneError (eight z k) p y)
    (i : Fin 8) : corrected y i = measure (eight z k i) p := by
  rw [corrected, fixed_squares z k p y h, ← eight_rows z k p i,
    Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

theorem locate_iff (p : Mark 4 → E) (y : Packet) (h : OneError (eight z k) p y)
    (i : Fin 8) : i ∈ flags y ↔ y i ≠ measure (eight z k i) p := by
  simp [flags, corrected_packet z k p y h]

theorem all_clear (p : Mark 4 → E) (y : Packet) (h : OneError (eight z k) p y) :
    flags y = ∅ ↔ ∀ i, y i = measure (eight z k i) p := by
  simp [Finset.ext_iff, locate_iff z k p y h]

theorem found (p : Mark 4 → E) (y : Packet) (h : OneError (eight z k) p y)
    (b : Fin 8) (hb : y b ≠ measure (eight z k b) p) : flags y = {b} := by
  ext i
  rw [locate_iff z k p y h, mem_singleton]
  exact ⟨fun hi => h i b hi hb, fun e => e.symm ▸ hb⟩

theorem answer_correct (p : Mark 4 → E) (y : Packet) (h : OneError (eight z k) p y)
    (r : Probe) : answer y r = measure r p := by
  have ht : (fun j : Fin 6 => fixedSquares y j.castSucc.castSucc) = edges p := by
    funext j
    rw [fixed_squares z k p y h, word, Fin.snoc_castSucc]
    fin_cases j <;> rfl
  rw [answer, ht, ← measurement_sq, Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

theorem eight_suffice : Corrects (eight z k) := by
  refine ⟨answer, ?_⟩
  intro X _ _ p y h
  exact answer_correct z k p y h

theorem optimum : IsLeast {n : ℕ | ∃ s : Fin n → Probe, Corrects s} 8 := by
  refine ⟨⟨eight 0 0, eight_suffice 0 0⟩, ?_⟩
  rintro n ⟨s, hs⟩
  exact eight_needed s hs

/-- Added slots can repeat comparisons. The decoder reads only the first eight. -/
theorem exists_iff (n : ℕ) : (∃ s : Fin n → Probe, Corrects s) ↔ 8 ≤ n := by
  constructor
  · rintro ⟨s, hs⟩
    exact eight_needed s hs
  · intro hn
    let take : Fin 8 → Fin n := Fin.castLE hn
    let s : Fin n → Probe := fun i => eight 0 0 (if h : i.val < 8 then ⟨i.val,h⟩ else 0)
    have keep (i : Fin 8) : s (take i) = eight 0 0 i := by simp [s, take, i.isLt]
    refine ⟨s, (fun y => answer (y ∘ take)), ?_⟩
    intro X _ _ p y h
    apply answer_correct 0 0
    intro i j hi hj
    rw [← keep i] at hi
    rw [← keep j] at hj
    exact Fin.ext (congrArg (@Fin.val n) (h (take i) (take j) hi hj))

/-! ## A second design requiring only two movable pairs

Keep the three distances to A, the CD distance and the AB to CD comparison.
The other three comparisons also fit among the ten allocations.
-/

noncomputable def small : Fin 8 → Probe :=
  let aa := ![2,0,0,0]
  let ab := ![1,1,0,0]
  let ad := ![1,0,0,1]
  let bc := ![0,1,1,0]
  let bd := ![0,1,0,1]
  let cd := ![0,0,1,1]
  let dd := ![0,0,0,2]
  ![compareSplits z k ad bd (by decide) (by decide),
    compareSplits z k ad cd (by decide) (by decide),
    compareSplits z k ad dd (by decide) (by decide),
    compareSplits z k aa bc (by decide) (by decide),
    compareSplits z k aa bd (by decide) (by decide),
    compareSplits z k ab cd (by decide) (by decide),
    compareSplits z k cd dd (by decide) (by decide),
    compareSplits z k bc dd (by decide) (by decide)]

theorem small_layer (i : Fin 8) :
    (small z k i).z = z ∧ (∑ j, (small z k i).a j) = 2 + ∑ j, k j := by
  have atLayer (a b : Allocation) (ha : ∑ j, a j = 2) (hb : ∑ j, b j = 2) :
      (compareSplits z k a b ha hb).z = z ∧
      (∑ j, (compareSplits z k a b ha hb).a j) = 2 + ∑ j, k j := by
    simp only [compareSplits, Pi.add_apply, sum_add_distrib, ha, and_self]
  fin_cases i <;> simp [small] <;> apply atLayer

noncomputable def shortWord (x : Table) : Packet :=
  ![x 0, x 1, x 2, 2*x 0 + 2*x 1 - x 3, 2*x 0 + 2*x 2 - x 4,
    x 1 + x 2 + x 3 + x 4 - x 0 - x 5, x 5, 2*x 4 + 2*x 5 - x 3]

noncomputable def unpack (v : Packet) : Table :=
  ![v 0, v 1, v 2, 2*v 0 + 2*v 1 - v 3, 2*v 0 + 2*v 2 - v 4, v 6]

theorem unpack_exact (x : Table) : unpack (shortWord x) = x := by
  funext i
  fin_cases i <;> simp [unpack, shortWord]

theorem small_rows (p : Mark 4 → E) (i : Fin 8) :
    measure (small z k i) p ^ 2 = shortWord (edges p) i := by
  rw [measurement_sq]
  generalize edges p = x
  fin_cases i <;> simp [small, compareSplits, row, shortWord]
  all_goals ring_nf

noncomputable def U : Packet := ![-3,-3,-3,1,1,1,1,0]
noncomputable def V : Packet := ![-2,2,-4,-1,2,0,-2,1]

theorem small_zero (x : Table) :
    check U (shortWord x) = 0 ∧ check V (shortWord x) = 0 := by
  constructor <;> simp [check, Fin.sum_univ_succ, U, V, shortWord] <;> ring

theorem small_directions (i j : Fin 8) (h : i ≠ j) :
    U i * V j ≠ V i * U j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [U, V]

noncomputable def smallAnswer (y : Packet) (r : Probe) : ℝ :=
  Real.sqrt (row r (unpack (amended U V (fun i => y i ^ 2))))

theorem small_correct (p : Mark 4 → E) (y : Packet) (h : OneError (small z k) p y)
    (r : Probe) : smallAnswer y r = measure r p := by
  have hc := square_recovery _ p y h U V _ small_directions (small_zero _) (small_rows z k p)
  rw [smallAnswer, hc, unpack_exact, ← measurement_sq,
    Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

theorem small_locate (p : Mark 4 → E) (y : Packet) (h : OneError (small z k) p y)
    (i : Fin 8) : y i ≠ smallAnswer y (small z k i) ↔ y i ≠ measure (small z k i) p := by
  rw [small_correct z k p y h]

theorem two_pairs_suffice : Corrects (small z k) := by
  refine ⟨smallAnswer, ?_⟩
  intro X _ _ p y h
  exact small_correct z k p y h

end OneLie

#print axioms OneLie.tail_survives
#print axioms OneLie.eight_needed
#print axioms OneLie.one_layer
#print axioms OneLie.extra_row
#print axioms OneLie.eight_rows
#print axioms OneLie.checks_zero
#print axioms OneLie.directions
#print axioms OneLie.syndrome
#print axioms OneLie.amend_correct
#print axioms OneLie.square_recovery
#print axioms OneLie.fixed_squares
#print axioms OneLie.corrected_packet
#print axioms OneLie.locate_iff
#print axioms OneLie.all_clear
#print axioms OneLie.found
#print axioms OneLie.answer_correct
#print axioms OneLie.eight_suffice
#print axioms OneLie.optimum
#print axioms OneLie.exists_iff
#print axioms OneLie.small_layer
#print axioms OneLie.unpack_exact
#print axioms OneLie.small_rows
#print axioms OneLie.small_zero
#print axioms OneLie.small_directions
#print axioms OneLie.small_correct
#print axioms OneLie.small_locate
#print axioms OneLie.two_pairs_suffice

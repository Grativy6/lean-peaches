import GeometricParity

/-!
# Known erasures and unknown errors in four-axis geometry

Each slot is one preselected ordinary distance within a report. Its label
stays available. Erased positions are marked and can contain arbitrary
fillers. Up to t other readings may be replaced by arbitrary real values.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex GeometricParity
namespace MixedRecovery

variable {n e t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Only the erasure set and the received numbers reach the decoder. -/
def Admissible (s : Fin n → Probe) (e t : ℕ) (p : Mark 4 → E)
    (lost : Finset (Fin n)) (y : Fin n → ℝ) : Prop :=
  lost.card ≤ e ∧ ∃ B : Finset (Fin n), B.card ≤ t ∧
    ∀ i, i ∉ lost → i ∉ B → y i = measure (s i) p

abbrev Decoder (n : ℕ) := Finset (Fin n) → (Fin n → ℝ) → Table

def Works (s : Fin n → Probe) (e t : ℕ) (read : Decoder n) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p : Mark 4 → X) (lost : Finset (Fin n)) (y : Fin n → ℝ),
    Admissible s e t p lost y → read lost y = edges p

def Protects (s : Fin n → Probe) (e t : ℕ) : Prop := ∃ read, Works s e t read

/-- Every retained set of at least n - (e + 2*t) rows has rank six. -/
def RankTest (s : Fin n → Probe) (e t : ℕ) : Prop :=
  ∀ S : Finset (Fin n), n ≤ S.card + e + 2*t →
    ∀ x x' : Table, (∀ i ∈ S, row (s i) x = row (s i) x') → x = x'

/-! ## Necessity -/

/-- Two possible senders can each spend t errors. The erased slots are shared. -/
theorem splice {s : Fin n → Probe} (h : Protects s e t)
    (S : Finset (Fin n)) (hs : n ≤ S.card + e + 2*t)
    (p q : Mark 4 → E) (agree : ∀ i ∈ S, measure (s i) p = measure (s i) q) :
    edges p = edges q := by
  obtain ⟨read, good⟩ := h
  let R := Sᶜ
  have hR : R.card = n - S.card := by simp [R, card_compl]
  obtain ⟨L, hL, hl⟩ := exists_subset_card_eq (min_le_right e R.card)
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (min_le_right t (R \ L).card)
  let C := (R \ L) \ B
  have hc : C.card ≤ t := by
    unfold C
    rw [card_sdiff hB, hb, card_sdiff hL]
    omega
  let y := fun i => if i ∈ B then measure (s i) q else measure (s i) p
  have hp : Admissible s e t p L y := by
    refine ⟨by omega, B, by omega, ?_⟩
    intro i _ hi
    exact if_neg hi
  have hq : Admissible s e t q L y := by
    refine ⟨by omega, C, hc, ?_⟩
    intro i hi hj
    by_cases bi : i ∈ B
    · exact if_pos bi
    · have si : i ∈ S := by
        by_contra no
        exact hj (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr no, hi⟩, bi⟩)
      exact (if_neg bi).trans (agree i si)
  exact (good p L y hp).symm.trans (good q L y hq)

/-- All formal differences of tables occur as differences of genuine
Euclidean tables. Use the six independent cuts and a common positive shift. -/
theorem realize_difference (x : Table) :
    ∃ p q : Mark 4 → Space 6, edges p - edges q = x := by
  obtain ⟨a, rfl⟩ := LinearMap.surjective_of_injective cuts_injective x
  let b : Table := fun i => |a i| + 1
  have hb : ∀ i, 0 ≤ b i := fun i => by dsimp [b]; positivity
  have ha : ∀ i, 0 ≤ (a + b) i := by
    intro i
    change 0 ≤ a i + (|a i| + 1)
    linarith [neg_le_abs (a i)]
  refine ⟨liftCuts (a + b), liftCuts b, ?_⟩
  rw [realize _ ha, realize _ hb, map_add, add_sub_cancel_right]

theorem necessary {s : Fin n → Probe} (h : Protects s e t) : RankTest s e t := by
  intro S hs x x' eq
  obtain ⟨p,q,hpq⟩ := realize_difference (x - x')
  have he : edges p = edges q := by
    apply splice h S hs
    intro i hi
    apply (sq_eq_sq₀ (show 0 ≤ measure _ _ from dist_nonneg)
      (show 0 ≤ measure _ _ from dist_nonneg)).mp
    rw [measurement_sq, measurement_sq, ← sub_eq_zero, ← map_sub, hpq, map_sub,
      eq i hi, sub_self]
  rw [he, sub_self] at hpq
  exact sub_eq_zero.mp hpq.symm

theorem lower_bound {s : Fin n → Probe} (h : Protects s e t) : 6 + e + 2*t ≤ n := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := n - (e + 2*t)) (by simp)
  let L : Table →ₗ[ℝ] (↥S → ℝ) := LinearMap.pi fun i => row (s i.val)
  have hinj : Function.Injective L := by
    intro x y eq
    exact necessary h S (by omega) x y (fun i hi => congrFun eq ⟨i,hi⟩)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hdim
  omega

/-! ## Sufficiency and exact location of the substitutions -/

/-- A candidate needs to fit all but t of the available squares. -/
def Fits (s : Fin n → Probe) (t : ℕ) (lost : Finset (Fin n)) (y : Fin n → ℝ)
    (x : Table) : Prop :=
  ∃ B : Finset (Fin n), B.card ≤ t ∧
    ∀ i, i ∉ lost → i ∉ B → row (s i) x = y i ^ 2

noncomputable def decode (s : Fin n → Probe) (t : ℕ) : Decoder n :=
  fun lost y => Classical.epsilon (Fits s t lost y)

theorem unique_fit {s : Fin n → Probe} (rank : RankTest s e t)
    {lost : Finset (Fin n)} (hl : lost.card ≤ e) {y : Fin n → ℝ}
    {x x' : Table} (h : Fits s t lost y x) (h' : Fits s t lost y x') : x = x' := by
  obtain ⟨B,hb,hx⟩ := h
  obtain ⟨C,hc,hx'⟩ := h'
  apply rank (lost ∪ B ∪ C)ᶜ
  · rw [card_compl, Fintype.card_fin]
    have h1 := card_union_le lost B
    have h2 := card_union_le (lost ∪ B) C
    omega
  intro i hi
  simp only [mem_compl, mem_union, not_or] at hi
  exact (hx i hi.1.1 hi.1.2).trans (hx' i hi.1.1 hi.2).symm

theorem decoder_correct {s : Fin n → Probe} (rank : RankTest s e t) :
    Works s e t (decode s t) := by
  intro X _ _ p lost y h
  obtain ⟨hl, B, hb, agree⟩ := h
  have fit : Fits s t lost y (edges p) := by
    refine ⟨B,hb,?_⟩
    intro i hi hj
    rw [agree i hi hj, measurement_sq]
  exact unique_fit rank hl (Classical.epsilon_spec (show ∃ x, Fits s t lost y x from
    ⟨edges p, fit⟩)) fit

theorem criterion (s : Fin n → Probe) : Protects s e t ↔ RankTest s e t :=
  ⟨necessary, fun h => ⟨decode s t, decoder_correct h⟩⟩

noncomputable def answer (s : Fin n → Probe) (t : ℕ) (lost : Finset (Fin n))
    (y : Fin n → ℝ) (r : Probe) : ℝ := Real.sqrt (row r (decode s t lost y))

theorem answer_correct {s : Fin n → Probe} (h : Protects s e t)
    (p : Mark 4 → E) (lost : Finset (Fin n)) (y : Fin n → ℝ)
    (ha : Admissible s e t p lost y) (r : Probe) :
    answer s t lost y r = measure r p := by
  rw [answer, decoder_correct (necessary h) p lost y ha, ← measurement_sq,
    Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

/-- Use the original values after decoding. A sign flip is visible too. -/
noncomputable def flags (s : Fin n → Probe) (t : ℕ) (lost : Finset (Fin n))
    (y : Fin n → ℝ) : Finset (Fin n) :=
  lostᶜ.filter fun i => y i ≠ answer s t lost y (s i)

theorem locate_iff {s : Fin n → Probe} (h : Protects s e t)
    (p : Mark 4 → E) (lost : Finset (Fin n)) (y : Fin n → ℝ)
    (ha : Admissible s e t p lost y) (i : Fin n) :
    i ∈ flags s t lost y ↔ i ∉ lost ∧ y i ≠ measure (s i) p := by
  rw [flags, mem_filter, mem_compl, answer_correct h p lost y ha]

/-! ## Six distinct positive arguments determine a polynomial missing degree five

We use repeated divided differences. The top two terms at degree k are
g * (s*x^(k-1) + x^k). Removing the root u replaces s by s + u. When the
remaining degree is one, no positive root can survive unless g is zero.
-/

def Roots (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℝ, k ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ f x = 0

theorem peel {k : ℕ} {f : ℝ → ℝ} (h : Roots (k+1) f) (q : ℝ → ℝ → ℝ)
    (step : ∀ u x, f x - f u = (x-u) * q u x) :
    ∃ u, 0 < u ∧ f u = 0 ∧ Roots k (q u) := by
  obtain ⟨S,hS,hf⟩ := h
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨u,(hf u hu).1,(hf u hu).2,S.erase u,?_,?_⟩
  · rw [card_erase_of_mem hu]
    omega
  intro x hx
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  refine ⟨(hf x hx).1, ?_⟩
  have eq := step u x
  rw [(hf x hx).2, (hf u hu).2, sub_self] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (sub_ne_zero.mpr ne)

private theorem deg_one (g s : ℝ) (hs : 0 ≤ s)
    (h : Roots 1 (fun x => g * (s + x))) : g = 0 := by
  obtain ⟨S,hS,hf⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp hS
  obtain ⟨pos,eq⟩ := hf x hx
  exact (mul_eq_zero.mp eq).resolve_right (by linarith)

private theorem deg_two (a g s : ℝ) (hs : 0 ≤ s)
    (h : Roots 2 (fun x => a + g * (s*x + x^2))) :
    a = 0 ∧ g = 0 := by
  obtain ⟨u,hu,eq,rest⟩ := peel h (fun u x =>
    g * ((s+u) + x)) (by intros; ring)
  have hg := deg_one g (s+u) (by linarith) rest
  simp [hg] at eq
  exact ⟨eq, hg⟩

private theorem deg_three (a b g s : ℝ) (hs : 0 ≤ s)
    (h : Roots 3 (fun x => a + b*x + g * (s*x^2 + x^3))) :
    a = 0 ∧ b = 0 ∧ g = 0 := by
  obtain ⟨u,hu,eq,rest⟩ := peel h (fun u x =>
    (b + g*(s + u)*u) +
    g * ((s+u)*x + x^2)) (by intros; ring)
  obtain ⟨hb, hg⟩ := deg_two _ g (s+u) (by linarith) rest
  simp [hg] at hb
  simp [hb, hg] at eq
  exact ⟨eq, hb, hg⟩

private theorem deg_four (a b c g s : ℝ) (hs : 0 ≤ s)
    (h : Roots 4 (fun x => a + b*x + c*x^2 + g * (s*x^3 + x^4))) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ g = 0 := by
  obtain ⟨u,hu,eq,rest⟩ := peel h (fun u x =>
    (b + c*u + g*(s*u + u^2)*u) +
    (c + g*(s + u)*u)*x +
    g * ((s+u)*x^2 + x^3)) (by intros; ring)
  obtain ⟨hb, hc, hg⟩ := deg_three _ _ g (s+u) (by linarith) rest
  simp [hg] at hc
  simp [hc, hg] at hb
  simp [hb, hc, hg] at eq
  exact ⟨eq, hb, hc, hg⟩

private theorem deg_five (a b c d g s : ℝ) (hs : 0 ≤ s)
    (h : Roots 5 (fun x => a + b*x + c*x^2 + d*x^3 + g * (s*x^4 + x^5))) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ g = 0 := by
  obtain ⟨u,hu,eq,rest⟩ := peel h (fun u x =>
    (b + c*u + d*u^2 + g*(s*u^2 + u^3)*u) +
    (c + d*u + g*(s*u + u^2)*u)*x +
    (d + g*(s + u)*u)*x^2 +
    g * ((s+u)*x^3 + x^4)) (by intros; ring)
  obtain ⟨hb, hc, hd, hg⟩ := deg_four _ _ _ g (s+u) (by linarith) rest
  simp [hg] at hd
  simp [hd, hg] at hc
  simp [hc, hd, hg] at hb
  simp [hb, hc, hd, hg] at eq
  exact ⟨eq, hb, hc, hd, hg⟩

private theorem deg_six (a b c d f g s : ℝ) (hs : 0 ≤ s)
    (h : Roots 6 (fun x => a + b*x + c*x^2 + d*x^3 + f*x^4 + g * (s*x^5 + x^6))) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 := by
  obtain ⟨u,hu,eq,rest⟩ := peel h (fun u x =>
    (b + c*u + d*u^2 + f*u^3 + g*(s*u^3 + u^4)*u) +
    (c + d*u + f*u^2 + g*(s*u^2 + u^3)*u)*x +
    (d + f*u + g*(s*u + u^2)*u)*x^2 +
    (f + g*(s + u)*u)*x^3 +
    g * ((s+u)*x^4 + x^5)) (by intros; ring)
  obtain ⟨hb, hc, hd, hf, hg⟩ := deg_five _ _ _ _ g (s+u) (by linarith) rest
  simp [hg] at hf
  simp [hf, hg] at hd
  simp [hd, hf, hg] at hc
  simp [hc, hd, hf, hg] at hb
  simp [hb, hc, hd, hf, hg] at eq
  exact ⟨eq, hb, hc, hd, hf, hg⟩

/-! ## An unlimited family of actual allocation comparisons -/

/-- A sufficient common pair budget. No claim of optimality for this cost. -/
noncomputable def budget (n : ℕ) := 1 + n + n^3

noncomputable def probe (z : Fin 4 → ℤ) (u T : ℕ) (h : budget u ≤ T) : Probe :=
  ⟨z, ![1,u,u^3,T - budget u], ![0,0,0,T], by
    simp [Fin.sum_univ_four, ← show 1 + u + u^3 = budget u from rfl]
    exact Nat.add_sub_of_le h⟩

noncomputable def packet (z : Fin 4 → ℤ) (n : ℕ) (i : Fin n) : Probe :=
  probe z (i.val+1) (budget n) (by
    have hi : i.val + 1 ≤ n := i.isLt
    have hp := Nat.pow_le_pow_left hi 3
    unfold budget
    omega)

theorem one_report (z : Fin 4 → ℤ) (i : Fin n) :
    (packet z n i).z = z ∧ ∑ j, (packet z n i).a j = budget n := by
  refine ⟨rfl, ?_⟩
  rw [(packet z n i).same]
  simp [packet, probe, Fin.sum_univ_four]

/-- Coefficients in powers 0, 1, 2, 3, 4, 6. -/
noncomputable def poly (x : Table) (u : ℝ) : ℝ :=
  x 2 + (x 2 + x 4 - x 0)*u + x 4*u^2 + (x 2 + x 5 - x 1)*u^3 +
    (x 4 + x 5 - x 3)*u^4 + x 5*u^6

theorem polynomial_row (z : Fin 4 → ℤ) (u T : ℕ) (h : budget u ≤ T) (x : Table) :
    row (probe z u T h) x = poly x (u : ℝ) := by
  simp [row, probe, poly, Nat.cast_sub h]
  unfold budget
  push_cast
  ring

theorem six_values {x : Table} (h : Roots 6 (poly x)) : x = 0 := by
  have hh := deg_six (x 2) (x 2 + x 4 - x 0) (x 4) (x 2 + x 5 - x 1)
    (x 4 + x 5 - x 3) (x 5) 0 le_rfl (by simpa only [zero_mul, zero_add, poly] using h)
  obtain ⟨h₂,h₀,h₄,h₁,h₃,h₅⟩ := hh
  funext i
  fin_cases i <;> simp <;> linarith

/-- Any six distinct positions suffice, even before imposing realizability. -/
theorem any_six (z : Fin 4 → ℤ) (S : Finset (Fin n)) (hc : 6 ≤ S.card)
    (x x' : Table) (h : ∀ i ∈ S, row (packet z n i) x = row (packet z n i) x') :
    x = x' := by
  let node : Fin n → ℝ := fun i => ((i.val + 1 : ℕ) : ℝ)
  have inj : Function.Injective node := by
    intro i j eq
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := ℝ) eq))
  apply sub_eq_zero.mp
  apply six_values
  refine ⟨S.image node, ?_, ?_⟩
  · rw [card_image_of_injective _ inj]
    exact hc
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  refine ⟨by dsimp [node]; positivity, ?_⟩
  have he : row (packet z n i) (x - x') = 0 := by rw [map_sub, h i hi, sub_self]
  unfold packet at he
  rw [polynomial_row] at he
  exact he

theorem construction (z : Fin 4 → ℤ) (h : 6 + e + 2*t ≤ n) :
    Protects (packet z n) e t := by
  apply (criterion _).mpr
  intro S hs
  exact any_six z S (by omega)

theorem exists_iff (n e t : ℕ) :
    (∃ s : Fin n → Probe, Protects s e t) ↔ 6 + e + 2*t ≤ n := by
  constructor
  · rintro ⟨s,h⟩
    exact lower_bound h
  · exact fun h => ⟨packet 0 n, construction 0 h⟩

theorem optimum (e t : ℕ) :
    IsLeast {n : ℕ | ∃ s : Fin n → Probe, Protects s e t} (6 + e + 2*t) := by
  refine ⟨(exists_iff _ _ _).mpr le_rfl, ?_⟩
  rintro m ⟨s,h⟩
  exact lower_bound h

/-! ## What can fail with a fixed pair budget? -/

/-- At equality, no six positions can include two proportional rows.
This also rules out a zero row, irrespective of repetitions of labels. -/
theorem no_parallel {s : Fin n → Probe} (h : Protects s e t)
    (tight : n = 6 + e + 2*t) (i j : Fin n) (ne : i ≠ j) (a : ℝ) :
    row (s i) ≠ a • row (s j) := by
  intro eq
  obtain ⟨S,sub,card⟩ := exists_superset_card_eq
    (s := ({i,j} : Finset (Fin n))) (n := 6) (by rw [card_pair ne]; omega)
    (by rw [Fintype.card_fin]; omega)
  have hi : i ∈ S := sub (by simp)
  have hj : j ∈ S.erase i := mem_erase.mpr ⟨ne.symm,sub (by simp)⟩
  let L : Table →ₗ[ℝ] (↥(S.erase i) → ℝ) := LinearMap.pi fun k => row (s k.val)
  have inj : Function.Injective L := by
    intro x y equal
    apply necessary h S (by omega)
    intro k hk
    by_cases ki : k = i
    · subst k
      have hj' : row (s j) x = row (s j) y := congrFun equal ⟨j,hj⟩
      rw [eq, LinearMap.smul_apply, LinearMap.smul_apply, hj']
    · exact congrFun equal ⟨k,mem_erase.mpr ⟨ki,hk⟩⟩
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hi] at dim
  omega

/-- A finite list of row directions puts a ceiling on the packet length
at equality. Any nonzero scalar multiples can share one representative. -/
theorem finite_cap {s : Fin n → Probe} (h : Protects s e t) (tight : n = 6 + e + 2*t)
    {ι : Type} [Fintype ι] (reps : ι → Table →ₗ[ℝ] ℝ) (label : Fin n → ι)
    (scale : Fin n → ℝ) (nz : ∀ i, scale i ≠ 0)
    (cover : ∀ i, row (s i) = scale i • reps (label i)) :
    n ≤ Fintype.card ι := by
  have inj : Function.Injective label := by
    intro i j eq
    by_contra ne
    apply no_parallel h tight i j ne (scale i / scale j)
    rw [cover i, cover j, eq, smul_smul, div_mul_cancel₀ _ (nz j)]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label inj

end MixedRecovery

#print axioms MixedRecovery.splice
#print axioms MixedRecovery.realize_difference
#print axioms MixedRecovery.necessary
#print axioms MixedRecovery.lower_bound
#print axioms MixedRecovery.unique_fit
#print axioms MixedRecovery.decoder_correct
#print axioms MixedRecovery.criterion
#print axioms MixedRecovery.answer_correct
#print axioms MixedRecovery.locate_iff
#print axioms MixedRecovery.peel
#print axioms MixedRecovery.one_report
#print axioms MixedRecovery.polynomial_row
#print axioms MixedRecovery.six_values
#print axioms MixedRecovery.any_six
#print axioms MixedRecovery.construction
#print axioms MixedRecovery.exists_iff
#print axioms MixedRecovery.optimum
#print axioms MixedRecovery.no_parallel
#print axioms MixedRecovery.finite_cap

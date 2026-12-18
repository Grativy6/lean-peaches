import EightMinimum
import OneLie
import Comparison

/-!
# The first two pair budgets

Connect the two error-correction specifications. Contrast the Porch's
two-pair construction with the case where no probe has more than one
cancelling pair available. Labels and probes remain fixed.
-/
noncomputable section
open Finset HistorySimplex HiddenSimplex
open GeometricParity (Probe Allocation measure)
open EightReadings (Corrects FindsAndFixes Near send)
namespace PairBudget

variable {n : ℕ}

/-- The two rooms quantify over the same receiver and error model. -/
theorem bridge (plan : Fin n → Probe) :
    FindsAndFixes plan ↔ OneLie.Corrects plan := EightReadings.flag_iff plan

/-- Every eight-reading design in the two chapters satisfies the same goal. -/
theorem three_designs (z : Fin 4 → ℤ) (k : Allocation) :
    FindsAndFixes (EightReadings.eight z) ∧
    FindsAndFixes (OneLie.eight z k) ∧ FindsAndFixes (OneLie.small z k) :=
  ⟨EightReadings.eight_suffice z, (bridge _).mpr (OneLie.eight_suffice z k),
    (bridge _).mpr (OneLie.two_pairs_suffice z k)⟩

def AtMost (m : ℕ) (plan : Fin n → Probe) : Prop :=
  ∀ i, ∑ j, (plan i).a j ≤ m

abbrev Edge := {e : Fin 4 × Fin 4 // e.1 < e.2}
abbrev Drawing := Mark 4 → Space 4

noncomputable def gap (p : Drawing) (e : Edge) :=
  dist (PairSums.pair p e.val.1) (PairSums.pair p e.val.2)

/-- The only possible allocations of at most one pair are corners.
At zero all four labels give the same zero allocation. -/
theorem little (a : Allocation) (h : ∑ i, a i ≤ 1) :
    ∃ i, a = corner (∑ k, a k) i := by
  by_cases empty : ∀ i, a i = 0
  · refine ⟨0, ?_⟩
    funext j
    simp [corner, empty]
  push_neg at empty
  obtain ⟨i,hi⟩ := empty
  have top := sum_erase_add _ a (mem_univ i)
  have hz : ∑ j ∈ univ.erase i, a j = 0 := by omega
  have eq : ∑ j, a j = a i := by omega
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · simp [corner,hj,eq]
  · rw [corner, if_neg hj]
    exact (sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le (a x))).mp hz j
      (mem_erase.mpr ⟨hj,mem_univ _⟩)

def Reads (s : Probe) (e : Edge) : Prop :=
  ∀ p q : Drawing, gap p e = gap q e → measure s p = measure s q

/-- A one-pair probe reads one edge, or is constant. A constant may be
assigned to any edge. This only weakens the counting obstruction. -/
theorem one_edge (s : Probe) (h : ∑ i, s.a i ≤ 1) : ∃ e : Edge, Reads s e := by
  obtain ⟨i,hi⟩ := little s.a h
  obtain ⟨j,hj⟩ := little s.b (s.same ▸ h)
  have eq (p : Drawing) : measure s p =
      ((∑ k, s.a k : ℕ) : ℝ) * dist (PairSums.pair p i) (PairSums.pair p j) := by
    conv_lhs => rw [GeometricParity.measure,hi,hj,← s.same]
    exact PairStretch.corner_distance p s.z _ i j
  rcases lt_trichotomy i j with lt|he|gt
  · refine ⟨⟨(i,j),lt⟩,?_⟩
    intro p q heq
    rw [eq,eq]
    exact congrArg (fun t : ℝ => ((∑ k, s.a k : ℕ) : ℝ)*t) heq
  · refine ⟨⟨(0,1),by decide⟩,?_⟩
    intro p q _
    rw [eq,eq,he,dist_self,dist_self]
  · refine ⟨⟨(j,i),gt⟩,?_⟩
    intro p q heq
    rw [eq,eq,dist_comm (PairSums.pair p i),dist_comm (PairSums.pair q i)]
    exact congrArg (fun t : ℝ => ((∑ k, s.a k : ℕ) : ℝ)*t) heq

noncomputable def ask (e : Edge) : Probe :=
  ⟨0, corner 1 e.val.1, corner 1 e.val.2,
    (corner_sum _ _).trans (corner_sum _ _).symm⟩

theorem ask_gap (p : Drawing) (e : Edge) : measure (ask e) p = gap p e := by
  rw [GeometricParity.measure,ask,PairStretch.corner_distance,Nat.cast_one,one_mul]
  rfl

/-- A pair of genuinely different drawings can be distinguished on any
one prescribed edge and nowhere else. -/
theorem isolate (e : Edge) :
    ∃ p q : Drawing, gap p e ≠ gap q e ∧ ∀ t : Edge, t ≠ e → gap p t = gap q t := by
  obtain ⟨p,q,_,same,_,diff⟩ := PairComparison.missing_entry _ _ e.property.ne
  refine ⟨p,q,diff,?_⟩
  intro t ht
  apply same
  · rintro ⟨x,y⟩
    exact ht (Subtype.ext (Prod.ext x y))
  · rintro ⟨x,y⟩
    have a := t.property
    rw [x,y] at a
    exact (not_lt_of_ge e.property.le) a

/-- If two true packets differ in at most two slots then a receiver for
one substitution forces the same answer to every query. -/
theorem agree_outside_two (plan : Fin n → Probe) (h : Corrects plan)
    (p q : Drawing) (s : Finset (Fin n)) (hs : s.card ≤ 2)
    (agree : ∀ i, i ∉ s → send plan p i = send plan q i) :
    ∀ w, measure w p = measure w q := by
  obtain ⟨f,hf⟩ := h
  by_cases non : s.Nonempty
  · obtain ⟨i,hi⟩ := non
    have one : (s.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
    let y : Fin n → ℝ := fun j => if j = i then send plan q j else send plan p j
    have badP (j : Fin n) (hj : y j ≠ send plan p j) : j = i := by
      by_contra hj'
      exact hj (if_neg hj')
    have badQ (j : Fin n) (hj : y j ≠ send plan q j) : j ∈ s.erase i := by
      have hji : j ≠ i := fun hji => hj (if_pos hji)
      refine mem_erase.mpr ⟨hji, ?_⟩
      by_contra hj'
      exact hj ((if_neg hji).trans (agree j hj'))
    have a : Near y (send plan p) := fun j k u v => (badP j u).trans (badP k v).symm
    have b : Near y (send plan q) := fun j k u v =>
      card_le_one.mp one j (badQ j u) k (badQ k v)
    exact fun w => (hf p y a w).symm.trans (hf q y b w)
  · have a : Near (send plan p) (send plan p) := fun _ _ u => (u rfl).elim
    have b : Near (send plan p) (send plan q) :=
      fun i _ u => (u (agree i (fun hi => non ⟨i,hi⟩))).elim
    exact fun w => (hf p _ a w).symm.trans (hf q _ b w)

/-- At most one movable pair per comparison forces three readings per edge. -/
theorem eighteen_needed (plan : Fin n → Probe) (h : AtMost 1 plan)
    (good : FindsAndFixes plan) : 18 ≤ n := by
  choose f reads using fun i => one_edge (plan i) (h i)
  have three (e : Edge) : 3 ≤ (univ.filter (fun i => f i = e)).card := by
    by_contra! bad
    obtain ⟨p,q,diff,other⟩ := isolate e
    have agree (i : Fin n) (hi : i ∉ univ.filter (fun i => f i = e)) :
        send plan p i = send plan q i :=
      reads i p q (other _ (fun he => hi (mem_filter.mpr ⟨mem_univ i,he⟩)))
    have same := agree_outside_two plan ((EightReadings.flag_iff _).mp good) p q
      (univ.filter (fun i => f i = e)) (by omega) agree (ask e)
    rw [ask_gap,ask_gap] at same
    exact diff same
  have total := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun i _ => mem_univ (f i))
  have c : Fintype.card Edge = 6 := by decide
  calc
    18 = ∑ _e : Edge, 3 := by simp [c]
    _ ≤ ∑ e : Edge, (univ.filter (fun i => f i = e)).card :=
        sum_le_sum fun e _ => three e
    _ = n := by rw [← total, card_univ, Fintype.card_fin]

/-- The Porch's ten allocations have exactly the minimum pair budget
for an eight-reading plan. -/
theorem two_is_minimum :
    IsLeast {t : ℕ | ∃ plan : Fin 8 → Probe, AtMost t plan ∧ FindsAndFixes plan} 2 := by
  constructor
  · refine ⟨OneLie.small 0 0,?_,(three_designs 0 0).2.2⟩
    intro i
    simpa using (OneLie.small_layer 0 0 i).2.le
  · rintro t ⟨plan,h,good⟩
    by_contra! bad
    have small : AtMost 1 plan := fun i => le_trans (h i) (by omega)
    have bound := eighteen_needed plan small good
    omega

/-! ## Matching upper bound for the one-pair restriction -/

noncomputable def labels : Fin 6 → Edge :=
  ![⟨(0,1),by decide⟩, ⟨(0,2),by decide⟩, ⟨(0,3),by decide⟩,
    ⟨(1,2),by decide⟩, ⟨(1,3),by decide⟩, ⟨(2,3),by decide⟩]

noncomputable def order : Fin 3 × Fin 6 ≃ Fin 18 := finProdFinEquiv

noncomputable def triple (i : Fin 18) : Probe := ask (labels (order.symm i).2)

theorem triple_budget : AtMost 1 triple := by
  intro i
  exact (corner_sum 1 (labels (order.symm i).2).val.1).le

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem direct_sq (p : Mark 4 → E) (i : Fin 6) :
    measure (ask (labels i)) p ^ 2 = GeometricParity.edges p i := by
  rw [GeometricParity.measure,ask,PairStretch.corner_distance,Nat.cast_one,one_mul]
  fin_cases i <;> rfl

/-- When two of three agree with the truth, compare the first two.
If they disagree then the third must be correct. -/
noncomputable def vote (y : Fin 18 → ℝ) (i : Fin 6) : ℝ :=
  if y (order (0,i)) = y (order (1,i)) then y (order (0,i)) else y (order (2,i))

theorem vote_correct (p : Mark 4 → E) (y : Fin 18 → ℝ)
    (h : Near y (send triple p)) (i : Fin 6) :
    vote y i = measure (ask (labels i)) p := by
  have only (u v : Fin 3)
      (hu : y (order (u,i)) ≠ measure (ask (labels i)) p)
      (hv : y (order (v,i)) ≠ measure (ask (labels i)) p) : u = v := by
    have bad (a : Fin 3) (ha : y (order (a,i)) ≠ measure (ask (labels i)) p) :
        y (order (a,i)) ≠ send triple p (order (a,i)) := by
      simpa only [send,triple,Equiv.symm_apply_apply] using ha
    exact congrArg Prod.fst (order.injective (h _ _ (bad u hu) (bad v hv)))
  rw [vote]
  split_ifs with eq
  · by_contra bad
    exact (show (0:Fin 3) ≠ 1 by decide) (only 0 1 bad (eq ▸ bad))
  · by_contra bad
    have a : y (order (0,i)) = measure (ask (labels i)) p := by
      by_contra x
      exact (show (0:Fin 3) ≠ 2 by decide) (only 0 2 x bad)
    have b : y (order (1,i)) = measure (ask (labels i)) p := by
      by_contra x
      exact (show (1:Fin 3) ≠ 2 by decide) (only 1 2 x bad)
    exact eq (a.trans b.symm)

theorem triple_suffices : FindsAndFixes triple := by
  apply (EightReadings.flag_iff _).mpr
  refine ⟨fun y w => Real.sqrt (GeometricParity.row w (fun i => (vote y i)^2)),?_⟩
  intro X _ _ p y hy w
  have table : (fun i => (vote y i)^2) = GeometricParity.edges p := by
    funext i
    rw [vote_correct p y hy,direct_sq]
  change Real.sqrt (GeometricParity.row w (fun i => (vote y i)^2)) = measure w p
  rw [table,← GeometricParity.measurement_sq,Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

/-- One movable pair costs exactly eighteen readings. -/
theorem one_pair_minimum :
    IsLeast {m : ℕ | ∃ plan : Fin m → Probe, AtMost 1 plan ∧ FindsAndFixes plan} 18 := by
  refine ⟨⟨triple,triple_budget,triple_suffices⟩,?_⟩
  rintro m ⟨plan,h,g⟩
  exact eighteen_needed plan h g

end PairBudget

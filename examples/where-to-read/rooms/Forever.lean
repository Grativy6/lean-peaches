import KeptPrice

/-! What stays true after the first flat step. A shortest later roster
must contain the entire flat winner. Every excluded name from an earlier
optimum costs one extra place at *each* subsequent budget. -/
namespace PrimeWorkshop.Frontier

variable {n k j p q : ℕ} {A D T X : Roster} {I : List ℕ}

/-- In a later optimum only one label can answer p's private panel.
Appending every column hit by p gives the reverse inclusion as well. -/
theorem permanent (lo : 2 ≤ n) (plan : stable n k D) (past : k+1 ≤ j)
    (now : best n j T) : D ⊆ T := by
  intro p hp
  obtain ⟨I,hi,need,hit,only⟩ := alone plan.1 hp
  have h : PrivatePanel n k D p I := ⟨hi,need,hit,only⟩
  obtain ⟨q,hq,pr,d⟩ := now.1 I ⟨by have := hi.1; omega,hi.2⟩ need
  have qp := h.cover plan hp pr d
  have pq : wider n p q := by
    refine ⟨pr,?_⟩
    intro i legal marked
    have more : valid n j (i::I) :=
      ⟨by simp only [List.length_cons]; have := hi.1; omega,
        List.forall_mem_cons.mpr ⟨legal,hi.2⟩⟩
    have yes := (common n p (i::I)).mpr
      (List.forall_mem_cons.mpr ⟨marked,(common ..).mp hit⟩)
    obtain ⟨r,mem,prime,div⟩ := now.1 _ more (fun eq => qp.1.not_dvd_one (eq ▸ yes))
    obtain ⟨ri,rest⟩ := List.forall_mem_cons.mp ((common ..).mp div)
    have rp := h.cover plan hp prime ((common ..).mpr rest)
    exact (one_replacement now hq mem qp rp) ▸ ri
  exact (read_prime (seen_label lo plan hp) pq qp).symm ▸ hq

/-- Fix the replacements once. Unrelated names can stay as they are. -/
structure Push (n : ℕ) (D : Roster) (f : ℕ → ℕ) : Prop where
  above : ∀ q, q.Prime → wider n q (f q)
  insideD : ∀ p ∈ D, ∀ q, wider n q p → f q ∈ D

theorem choose_push (n : ℕ) (D : Roster) : ∃ f, Push n D f := by
  classical
  let f (q : ℕ) := if h : ∃ p ∈ D, wider n q p then h.choose else q
  refine ⟨f,?_,?_⟩
  · intro q pr
    unfold f
    split
    · rename_i yes
      exact yes.choose_spec.2
    exact ⟨pr,fun _ _ d => d⟩
  intro p mem q w
  have yes : ∃ r ∈ D, wider n q r := ⟨p,mem,w⟩
  unfold f
  split
  · rename_i a
    exact a.choose_spec.1
  contradiction

variable {f : ℕ → ℕ}

theorem Push.good (hf : Push n D f) (h : serves n j T) : serves n j (T.image f) := by
  intro I ok bad
  obtain ⟨q,hq,pr,d⟩ := h _ ok bad
  have w := hf.above q pr
  exact ⟨_,Finset.mem_image_of_mem f hq,w.1,(common ..).mpr
    fun i hi => w.2 i (ok.2 i hi) ((common ..).mp d i hi)⟩

theorem Push.label (hf : Push n D f) (plan : stable n k D) (hp : p ∈ D)
    (h : PrivatePanel n k D p I) (pr : q.Prime) (hit : q ∣ value n I) : f q = p := by
  have mem := hf.insideD p hp q (h.cover plan hp pr hit)
  have w := hf.above q pr
  exact h.only _ mem w.1 ((common ..).mpr
    fun i hi => w.2 i (h.validAt.2 i hi) ((common ..).mp hit i hi))

theorem Push.old (hf : Push n D f) (plan : stable n k D)
    (early : best n k A) : A.image f = D := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_le.trans (early.2 _ plan.1.1))
  intro p hp
  obtain ⟨I,hi,need,hit,only⟩ := alone plan.1 hp
  obtain ⟨q,hq,pr,d⟩ := early.1 _ hi need
  exact Finset.mem_image.mpr ⟨q,hq,hf.label plan hp ⟨hi,need,hit,only⟩ pr d⟩

/-- Push a later list up to D's names. Each retained name of X outside D
collapses onto an already occupied place in the image. -/
theorem Push.saving (hf : Push n D f) (lo : 2 ≤ n) (plan : stable n k D)
    (early : best n k A) (old : X ⊆ A) (past : k+1 ≤ j)
    (ok : serves n j T) (keep : X ⊆ T) :
    (T.image f).card + (X \ D).card ≤ T.card := by
  have later : serves n (k+1) T := fun I h => ok I ⟨h.1.trans past,h.2⟩
  have full : D ⊆ (T \ (X \ D)).image f := by
    intro p hp
    obtain ⟨I,hi,need,hit,only⟩ := alone plan.1 hp
    have h : PrivatePanel n k D p I := ⟨hi,need,hit,only⟩
    obtain ⟨q,mem,pr,d⟩ := h.avoid lo early plan hp later
    obtain ⟨inT,out⟩ := Finset.mem_sdiff.mp mem
    refine Finset.mem_image.mpr ⟨q,Finset.mem_sdiff.mpr ⟨inT,?_⟩,hf.label plan hp h pr d⟩
    exact fun hx => out (Finset.mem_sdiff.mpr
      ⟨old (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩)
  have sub : T.image f ⊆ (T \ (X \ D)).image f := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    by_cases lost : q ∈ X \ D
    · apply full
      rw [← hf.old plan early]
      exact Finset.mem_image_of_mem _ (old (Finset.mem_sdiff.mp lost).1)
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hq,lost⟩)
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  have insideT : X \ D ⊆ T := fun _ h => keep (Finset.mem_sdiff.mp h).1
  exact (Nat.add_le_add_right le _).trans_eq (Finset.card_sdiff_add_card_eq_card insideT)

theorem restore (has : D ⊆ T) (ok : serves n j T) (X : Roster) :
    serves n j (T ∪ X) ∧ (T ∪ X).card ≤ T.card + (X \ D).card := by
  constructor
  · intro I hi bad
    obtain ⟨q,mem,h⟩ := ok _ hi bad
    exact ⟨q,Finset.mem_union_left _ mem,h⟩
  have sub : T ∪ X ⊆ T ∪ (X \ D) := by
    intro p hp
    rcases Finset.mem_union.mp hp with ht|hx
    · exact Finset.mem_union_left _ ht
    by_cases hd : p ∈ D
    · exact Finset.mem_union_left _ (has hd)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hd⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le ..)

/-- Every single later minimum pays the same exact surcharge. -/
theorem permanent_price (lo : 2 ≤ n) (plan : stable n k D)
    (early : best n k A) (old : X ⊆ A) (past : k+1 ≤ j) (now : best n j T) :
    serves n j (T ∪ X) ∧ (T ∪ X).card = T.card + (X \ D).card ∧
    ∀ B, X ⊆ B → serves n j B → (T ∪ X).card ≤ B.card := by
  obtain ⟨f,hf⟩ := choose_push n D
  obtain ⟨ok,le⟩ := restore (permanent lo plan past now) now.1 X
  have charge (B : Roster) (kept : X ⊆ B) (works : serves n j B) :
      T.card + (X \ D).card ≤ B.card :=
    (Nat.add_le_add_right (now.2 _ (hf.good works)) _).trans
      (hf.saving lo plan early old past works kept)
  exact ⟨ok,le_antisymm le (charge _ Finset.subset_union_right ok),
    fun B kept works => le.trans (charge B kept works)⟩

/-- Equivalence for the entire future, including schedules that cannot
meet every individual minimum. The two sides use the same old budget k. -/
theorem permanent_caps (lo : 2 ≤ n) (plan : stable n k D)
    (early : best n k A) (old : X ⊆ A) (cap : ℕ → ℕ) :
    (∃ L : ℕ → Roster, Monotone L ∧ ∀ j, k+1 ≤ j →
      serves n j (L j) ∧ X ⊆ L j ∧ (L j).card ≤ cap j) ↔
    (∃ L : ℕ → Roster, Monotone L ∧ ∀ j, k+1 ≤ j →
      serves n j (L j) ∧ (L j).card + (X \ D).card ≤ cap j) := by
  obtain ⟨f,hf⟩ := choose_push n D
  constructor
  · rintro ⟨L,grow,run⟩
    refine ⟨fun j => (L j).image f,fun _ _ h => Finset.image_subset_image (grow h),?_⟩
    intro j past
    obtain ⟨ok,kept,limit⟩ := run j past
    exact ⟨hf.good ok,(hf.saving lo plan early old past ok kept).trans limit⟩
  rintro ⟨L,grow,run⟩
  refine ⟨fun j => (L j).image f ∪ X,
    fun _ _ h => Finset.union_subset_union (Finset.image_subset_image (grow h))
      (Finset.Subset.refl _),?_⟩
  intro j past
  obtain ⟨ok,limit⟩ := run j past
  have has : D ⊆ (L j).image f := by
    intro p hp
    obtain ⟨I,hi,need,hit,only⟩ := alone plan.1 hp
    obtain ⟨q,hq,pr,d⟩ := ok I ⟨hi.1.trans ((Nat.le_succ _).trans past),hi.2⟩ need
    exact Finset.mem_image.mpr ⟨q,hq,hf.label plan hp ⟨hi,need,hit,only⟩ pr d⟩
  obtain ⟨works,le⟩ := restore has (hf.good ok) X
  exact ⟨works,Finset.subset_union_right,
    le.trans ((Nat.add_le_add_right Finset.card_image_le _).trans limit)⟩

#print axioms permanent
#print axioms permanent_price
#print axioms permanent_caps
end PrimeWorkshop.Frontier

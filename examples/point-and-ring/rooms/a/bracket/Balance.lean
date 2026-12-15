import TestPair

/-! A horizontal cut through the two error envelopes extracts matching
numbers of useful probes. The selected sets need not exhaust the array. -/
noncomputable section
namespace RingLab.Probe.Band
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def ltSet (a : I → ℝ) (t : ℝ) := univ.filter (fun i ↦ a i < t)
def leSet (a : I → ℝ) (t : ℝ) := univ.filter (fun i ↦ a i ≤ t)

theorem quantile [Nonempty I] (a : I → ℝ) (b : J → ℝ) (d : ℝ) :
    ∃ t, (ltSet a t).card ≤ (leSet b (d-t)).card ∧
      (ltSet b (d-t)).card ≤ (leSet a t).card := by
  classical
  let knots := (univ.image a) ∪ (univ.image fun j ↦ d-b j)
  have ne : knots.Nonempty := (univ_nonempty.image a).mono subset_union_left
  obtain ⟨top,mem,upper⟩ := exists_max_image knots id ne
  let allowed := knots.filter fun t ↦ (ltSet b (d-t)).card ≤ (leSet a t).card
  have last : top ∈ allowed := by
    refine mem_filter.mpr ⟨mem,?_⟩
    have empty : ltSet b (d-top)=∅ := by
      apply eq_empty_of_forall_notMem
      intro j h
      have p : d-b j ≤ top := upper _ (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ j))))
      linarith [(mem_filter.mp h).2]
    rw [empty,card_empty];omega
  obtain ⟨t,h,minimal⟩ := exists_min_image allowed id ⟨top,last⟩
  refine ⟨t,?_,(mem_filter.mp h).2⟩
  by_cases no : ltSet a t=∅
  · simp [no]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr no
  have lower : (knots.filter (· < t)).Nonempty :=
    ⟨a i,mem_filter.mpr ⟨mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ i))),
      (mem_filter.mp hi).2⟩⟩
  obtain ⟨s,hs,before⟩ := exists_max_image _ id lower
  obtain ⟨inside,less⟩ := mem_filter.mp hs
  have fail : (leSet a s).card < (ltSet b (d-s)).card :=
    lt_of_not_ge fun e ↦ less.not_ge (minimal s (mem_filter.mpr ⟨inside,e⟩))
  have left : ltSet a t ⊆ leSet a s := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,before (a j) (mem_filter.mpr
      ⟨mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ j))),(mem_filter.mp hj).2⟩)⟩
  have right : ltSet b (d-s) ⊆ leSet b (d-t) := by
    intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! wrong
    have p : d-b j ≤ s := before _ (mem_filter.mpr
      ⟨mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ j))),by linarith⟩)
    linarith [(mem_filter.mp hj).2]
  exact (card_le_card left).trans (fail.le.trans (card_le_card right))

theorem choose_sets [Nonempty I] (a : I → ℝ) (b : J → ℝ) (d : ℝ) :
    ∃ t s u, s ⊆ leSet a t ∧ ltSet a t ⊆ s ∧ u ⊆ leSet b (d-t) ∧
      ltSet b (d-t) ⊆ u ∧ s.card=u.card := by
  obtain ⟨t,left,right⟩ := quantile a b d
  have step {X : Type} [Fintype X] (f : X → ℝ) (v : ℝ) : ltSet f v ⊆ leSet f v :=
    fun _ h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.le⟩
  let m := max (ltSet a t).card (ltSet b (d-t)).card
  obtain ⟨s,small,large,x⟩ := exists_subsuperset_card_eq (step a t)
    (le_max_left _ _ : (ltSet a t).card≤m) (max_le (card_le_card (step a t)) right)
  obtain ⟨u,lo,hi,y⟩ := exists_subsuperset_card_eq (step b (d-t))
    (le_max_right _ _ : (ltSet b (d-t)).card≤m) (max_le left (card_le_card (step b (d-t))))
  exact ⟨t,s,u,large,small,hi,lo,x.trans y.symm⟩

def joined (A : Array I) (B : Array J) : I ⊕ J → Circle := Sum.elim A.p B.p
def widthAt (A : Array I) (B : Array J) (d t : ℝ) : I ⊕ J → ℝ :=
  Sum.elim (fun i ↦ (t-A.a i)/4) (fun j ↦ (d-t-B.a j)/4)

theorem split {A : Array I} {B : Array J} {d : ℝ} (ok : Covers A B d) (t : ℝ)
    (s : Finset I) (u : Finset J) (l : ltSet A.a t ⊆ s) (r : ltSet B.a (d-t) ⊆ u)
    (z : Circle) :
    ∃ k ∈ s.disjSum u, dist (joined A B k) z < widthAt A B d t k := by
  obtain ⟨i,j,h⟩ := ok z
  unfold loss at h
  by_cases left : 4*dist (A.p i) z < t-A.a i
  · refine ⟨.inl i,inl_mem_disjSum.mpr (l (mem_filter.mpr
      ⟨mem_univ _,by linarith [dist_nonneg (x:=A.p i) (y:=z)]⟩)),?_⟩
    change dist (A.p i) z < (t-A.a i)/4
    linarith
  refine ⟨.inr j,inr_mem_disjSum.mpr (r (mem_filter.mpr
    ⟨mem_univ _,by linarith [dist_nonneg (x:=B.p j) (y:=z)]⟩)),?_⟩
  change dist (B.p j) z < (d-t-B.a j)/4
  linarith

omit [Fintype I] [Fintype J] in
theorem total_width (A : Array I) (B : Array J) (d t : ℝ)
    {s : Finset I} {u : Finset J} (eq : s.card=u.card) :
    (∑ k ∈ s.disjSum u, 2*widthAt A B d t k) =
      (s.card*d - ∑ i ∈ s, A.a i - ∑ j ∈ u, B.a j)/2 := by
  rw [sum_disjSum]
  simp only [widthAt,Sum.elim_inl,Sum.elim_inr,←mul_sum,←sum_div,sum_sub_distrib,
    sum_const,nsmul_eq_mul,eq]
  ring

def spare (a : I → ℝ) (b : J → ℝ) (d : ℝ) (s : Finset I) (u : Finset J) :=
  s.card*d - (∑ i ∈ s, a i) - (∑ j ∈ u, b j) - 2

theorem balance {A : Array I} {B : Array J} {d : ℝ} (ok : Covers A B d) :
    ∃ (s : Finset I) (u : Finset J), s.card=u.card ∧ 0<spare A.a B.a d s u := by
  classical
  have : Nonempty I := ⟨(ok 0).choose⟩
  obtain ⟨t,s,u,a,l,b,r,eq⟩ := choose_sets A.a B.a d
  let f := widthAt A B d t
  let v := s.disjSum u
  let live := v.filter fun k ↦ 0<f k
  have arcs : ∀ z, ∃ k ∈ live, dist (joined A B k) z < f k := by
    intro z
    obtain ⟨k,hk,h⟩ := split ok t s u l r z
    exact ⟨k,mem_filter.mpr ⟨hk,dist_nonneg.trans_lt h⟩,h⟩
  have bound := budget_length (fun k h ↦ (mem_filter.mp h).2) arcs
  have pos (k) (h : k ∈ v) : 0 ≤ 2*f k := by
    cases k with
    | inl i =>
      change 0 ≤ 2*((t-A.a i)/4)
      linarith [(mem_filter.mp (a (inl_mem_disjSum.mp h))).2]
    | inr j =>
      change 0 ≤ 2*((d-t-B.a j)/4)
      linarith [(mem_filter.mp (b (inr_mem_disjSum.mp h))).2]
  have gt : 1 < ∑ k ∈ s.disjSum u, 2*widthAt A B d t k :=
    bound.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k hk _ ↦ pos k hk))
  rw [total_width _ _ _ _ eq] at gt
  refine ⟨s,u,eq,?_⟩
  unfold spare
  linarith

#print axioms quantile
#print axioms split
#print axioms balance
end RingLab.Probe.Band

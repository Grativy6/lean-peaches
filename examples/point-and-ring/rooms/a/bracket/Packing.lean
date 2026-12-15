import Accounts

/-! Near the target price the tight pair has almost no overlap.
Every selected outer position requires its own inner probe. -/
noncomputable section
namespace RingLab.Probe.Band
open Finset Metric MeasureTheory
open scoped Classical

private theorem separate {X : Type} {s : Finset X} {p : X → Circle} {r : X → ℝ}
    (pos : ∀ i ∈ s, 0.001 ≤ 4 * r i)
    (cov : ∀ z, ∃ i ∈ s, dist (p i) z < r i)
    (thin : ∑ i ∈ s, 2*r i < 1.0005)
    {i j : X} (hi : i ∈ s) (hj : j ∈ s) (ne : i≠j) (large : 0.058 ≤ 4*r j) :
    0.057 < 4*dist (p i) (p j) := by
  by_contra! near
  let disk := fun k ↦ closedBall (p k) (r k)
  let rest := ⋃ k ∈ s.erase i, disk k
  have whole : (Set.univ : Set Circle) ⊆ rest ∪ disk i := by
    intro z _
    obtain ⟨k,hk,h⟩ := cov z
    have ok : z ∈ disk k := mem_closedBall.mpr ((dist_comm _ _).trans_le h.le)
    by_cases eq : k=i
    · exact Or.inr (eq ▸ ok)
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨k,mem_erase.mpr ⟨eq,hk⟩,ok⟩)
  have hit : closedBall (p i) 0.00025 ⊆ rest ∩ disk i := by
    intro z hz
    have close := mem_closedBall.mp hz
    refine ⟨Set.mem_iUnion₂.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,?_⟩,?_⟩
    · exact mem_closedBall.mpr (by linarith [dist_triangle z (p i) (p j)])
    exact mem_closedBall.mpr (by linarith [pos _ hi])
  have lower := measureReal_mono (μ:=volume) whole (measure_ne_top _ _)
  rw [measureReal_def,UnitAddCircle.measure_univ,ENNReal.toReal_one] at lower
  have duplicate := measureReal_mono (μ:=volume) hit (measure_ne_top _ _)
  rw [measureReal_def,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (by norm_num)] at duplicate
  norm_num at duplicate
  have eq := measureReal_union_add_inter (μ:=volume) (s:=rest) (t:=disk i)
    measurableSet_closedBall (measure_ne_top _ _) (measure_ne_top _ _)
  have bound : volume.real rest ≤ ∑ k ∈ s.erase i, 2*r k :=
    (measureReal_biUnion_finset_le (s.erase i) disk).trans
      (sum_le_sum (fun k hk ↦ arc_length _ (by linarith [pos k (mem_of_mem_erase hk)])))
  rw [sum_erase_eq_sub hi] at bound
  have last : volume.real (disk i) ≤ 2*r i := arc_length _ (by linarith [pos i hi])
  linarith

variable {I J K : Type} [Fintype I] [Fintype J]
  {A : Array I} {B : Array J} {C : Array K}
  {s t : Finset I} {u : Finset J} {v : Finset K}

set_option maxHeartbeats 250000 in
theorem spacing (ok : Covers A B ceilingB) (same : s.card=u.card)
    (hold : Close A B C s t u v) (j : J) (hj : j ∈ u) :
    (∀ i ∈ s, 0.057 < 4*dist (A.p i) (B.p j)) ∧
    (∀ k ∈ u, k≠j → 0.057 < 4*dist (B.p k) (B.p j)) := by
  let r := widthAt A B ceilingB 0.07
  have l : ltSet A.a 0.07 ⊆ s := by
    intro i hi
    by_contra miss
    have e : A.a i<0.07 := (mem_filter.mp hi).2
    linarith only [hold.outsideA i miss,e]
  have bsub : ltSet B.a (ceilingB-0.07) ⊆ u := by
    intro i hi
    by_contra miss
    have e : B.a i<ceilingB-0.07 := (mem_filter.mp hi).2
    have small : ceilingB < 1 := by norm_num [ceilingB]
    linarith only [hold.outsideB i miss,e,small]
  have big (k : J) (hk : k ∈ u) : 0.058 ≤ 4*r (.inr k) := by
    simp only [r,widthAt,Sum.elim_inr]
    have a : B.a k < 0.069 := (hold.tight _ hk).2
    have large : 0.197<ceilingB := by norm_num [ceilingB]
    linarith only [a,large]
  have pos : ∀ x ∈ s.disjSum u, 0.001 ≤ 4*r x := by
    rintro (i|k) h
    · have a : A.a i < 0.069 := (hold.mid _ (inl_mem_disjSum.mp h)).2
      simp only [r,widthAt,Sum.elim_inl]
      linarith only [a]
    exact le_trans (by norm_num : (0.001:ℝ) ≤ 0.058) (big k (inr_mem_disjSum.mp h))
  have thin : ∑ x ∈ s.disjSum u, 2*r x < 1.0005 := by
    unfold r
    rw [total_width _ _ _ _ same]
    have bound := hold.excess
    unfold spare at bound
    linarith only [bound]
  have aux (i : I ⊕ J) (hi : i ∈ s.disjSum u) (ne : i≠Sum.inr j) :
      0.057 < 4*dist (joined A B i) (joined A B (.inr j)) :=
    separate pos (split ok 0.07 s u l bsub) thin hi (inr_mem_disjSum.mpr hj) ne (big j hj)
  exact ⟨fun i hi ↦ aux (.inl i) (inl_mem_disjSum.mpr hi) (by simp),
    fun k hk ne ↦ aux (.inr k) (inr_mem_disjSum.mpr hk) (fun e ↦ ne (Sum.inr.inj e))⟩

theorem inject (ok : Covers A B ceilingB) (other : Covers A C ceilingC)
    (same : s.card=u.card) (hold : Close A B C s t u v) : u.card≤v.card := by
  have next (j : ↥u) : ∃ k : ↥v, 4*dist (C.p k.val) (B.p j.val)<0.025 := by
    obtain ⟨i,k,reach⟩ := other (B.p j.val)
    unfold loss ceilingC at reach
    have d1 : 0≤dist (A.p i) (B.p j.val) := dist_nonneg
    have d2 : 0≤dist (C.p k) (B.p j.val) := dist_nonneg
    have hi : i ∈ s := by
      by_contra miss
      linarith [hold.outsideA i miss,C.pos k]
    have hk : k ∈ v := by
      by_contra miss
      linarith [hold.outsideC k miss,A.pos i]
    have x : 0.061<A.a i := (hold.mid i hi).1
    have y : 0.130<C.a k := hold.loose k hk
    exact ⟨⟨k,hk⟩,by linarith [(spacing ok same hold j.val j.property).1 i hi]⟩
  choose f close using next
  apply card_le_card_of_injective (f:=f)
  intro i j eq
  apply Subtype.ext
  by_contra ne
  have gap := (spacing ok same hold j.val j.property).2 i.val i.property ne
  have first := close i
  rw [eq] at first
  linarith [close j,dist_triangle_left (B.p i.val) (B.p j.val) (C.p (f j).val)]

theorem fixed_counts (ok : Covers A B ceilingB) (other : Covers A C ceilingC)
    (same : s.card=u.card) (more : t.card=v.card) (hold : Close A B C s t u v) :
    s=t ∧ s.card=29 ∧ u.card=29 ∧ v.card=29 := by
  have order := inject ok other same hold
  have sizes := hold.counts
  exact ⟨(eq_of_subset_of_card_le hold.sub (by omega)).symm, by omega, by omega, by omega⟩

#print axioms spacing
#print axioms inject
#print axioms fixed_counts
end RingLab.Probe.Band

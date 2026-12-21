import OneEdge.CutTools

/-! Moving both worlds by the same bijection preserves conflicts. -/
namespace OneEdge.Cut
open SimpleGraph
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]

private theorem bound (G : SimpleGraph α) {g : World β} (i : G ≃g g.val) :
    G.maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le
  intro x
  rw [← i.degree_eq x]
  exact three g _

def pull (e : α ≃ β) (g : World β) : World α := by
  let i := Iso.comap e g.val
  refine ⟨g.val.comap e, i.connected_iff.mpr g.property.1,
    by rw [Fintype.card_congr e]; exact g.property.2.1, ?_⟩
  exact bound _ i

def liftIso (e : α ≃ β) (g : World β) : (pull e g).val ≃g g.val := Iso.comap e g.val

theorem iso_leaf {g : World α} {h : World β} (i : g.val ≃g h.val) :
    leafBit g = leafBit h := by
  apply Bool.eq_iff_iff.mpr
  simp only [leafBit,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨i v,(i.degree_eq v).trans hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨i.symm v,(i.symm.degree_eq v).trans hv⟩

theorem iso_dist {g : World α} {h : World β} (i : g.val ≃g h.val) (x y : α) :
    h.val.dist (i x) (i y) = g.val.dist x y := by
  have le {A B : Type} [Fintype A] [Fintype B] {u : World A} {v : World B}
      (j : u.val ≃g v.val) (a b : A) :
      v.val.dist (j a) (j b) ≤ u.val.dist a b :=
    labelLower u.property.1 a (fun z => v.val.dist (j a) (j z)) dist_self
      (fun _ _ e => oneStep (j.map_adj_iff.mpr e) _) b
  apply le_antisymm (le i x y)
  simpa using le i.symm (i x) (i y)

theorem iso_pass {g : World α} {h : World β} (i : g.val ≃g h.val) (o : α) (d : ℕ) :
    Pass g o d ↔ Pass h (i o) d := by
  have next {A B : Type} [Fintype A] [Fintype B] {u : World A} {v : World B}
      (j : u.val ≃g v.val) (a : A) : Pass u a d → Pass v (j a) d := by
    rintro ⟨x,⟨ax,y,xy,dy⟩,unique⟩
    refine ⟨j x,⟨j.map_adj_iff.mpr ax,j y,j.map_adj_iff.mpr xy,(j.degree_eq y).trans dy⟩,?_⟩
    rintro w ⟨aw,z,wz,dz⟩
    obtain ⟨w,rfl⟩ := j.surjective w
    obtain ⟨z,rfl⟩ := j.surjective z
    exact congrArg j (unique w ⟨j.map_adj_iff.mp aw,z,j.map_adj_iff.mp wz,
      (j.degree_eq z).symm.trans dz⟩)
  exact ⟨next i o, fun h => by simpa using next i.symm _ h⟩

variable [DecidableEq α] [DecidableEq β]

theorem pull_clash (e : α ≃ β) {g h : World β} (edge : Clash g h) :
    Clash (pull e g) (pull e h) := by
  obtain ⟨o,same,diff⟩ := edge
  obtain ⟨x,rfl⟩ := e.surjective o
  have s := (same_iff _ _ _).mp same
  have dd (u : World β) (v : α) : (pull e u).val.dist x v = u.val.dist (e x) (e v) :=
    (iso_dist (liftIso e u) x v).symm
  refine ⟨x,(same_iff _ _ _).mpr ⟨fun v => by rw [dd,dd,s.row],?_⟩,?_⟩
  · intro v hv w
    rw [dd] at hv
    exact s.localAdj (e v) hv (e w)
  · rw [pass_answer,pass_answer,iso_leaf (liftIso e g),iso_leaf (liftIso e h),
      iso_pass (liftIso e g),iso_pass (liftIso e h)]
    rw [pass_answer,pass_answer] at diff
    exact diff

end OneEdge.Cut

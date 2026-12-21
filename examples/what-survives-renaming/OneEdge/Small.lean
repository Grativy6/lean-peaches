import OneEdge.Carry

/-! Below eight vertices all leafless ends of conflicts have one shape. -/
namespace OneEdge.Cut.Small
open SimpleGraph Finset
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {g h : World α}

theorem different {o : α} (s : Same g h o) (ne : g ≠ h) :
    ∃ x y, x ≠ y ∧ 2 < g.val.dist o x ∧ 2 < g.val.dist o y := by
  by_contra bad
  apply ne
  apply Subtype.ext
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases eq : x = y
  · simp [eq]
  by_cases hx : g.val.dist o x ≤ 2
  · exact s.localAdj x hx y
  have hy : g.val.dist o y ≤ 2 := by
    by_contra hy
    exact bad ⟨x,y,eq,by omega,by omega⟩
  rw [adj_comm, adj_comm (G := h.val)]
  exact s.localAdj y hy x

omit [DecidableEq α] in
theorem layerTwo (g : World α) (o v : α) (far : 2 ≤ g.val.dist o v) :
    ∃ z, g.val.dist o z = 2 := by
  suffices ∀ n w, g.val.dist o w = n → 2 ≤ n → ∃ z, g.val.dist o z = 2 from
    this _ v rfl far
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw lo
    by_cases eq : n = 2
    · exact ⟨w,hw.trans eq⟩
    obtain ⟨u,_,hu⟩ := down (g := g) (o := o) (v := w) (by omega)
    exact ih _ (by omega : g.val.dist o u < n) u rfl (by omega)

def names (o a b c z x y : α) (i : Fin 7) : α :=
  match i.val with
  | 0 => o
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => z
  | 5 => x
  | _ => y

omit [Fintype α] [DecidableEq α] in
theorem name_inj {o a b c z x y : α} (d : α → ℕ)
    (do' : d o = 0) (da : d a = 1) (db : d b = 1) (dc : d c = 1)
    (dz : d z = 2) (dx : 2 < d x) (dy : 2 < d y)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (xy : x ≠ y) :
    Function.Injective (names o a b c z x y) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | simp only [names, Fin.reduceFinMk] ; grind

structure Frame (g : World α) (o a b c z x y : α) : Prop where
  hit : Pass g o 2
  oa : g.val.Adj o a
  ob : g.val.Adj o b
  oc : g.val.Adj o c
  az : g.val.Adj a z
  dz : g.val.dist o z = 2
  dx : 2 < g.val.dist o x
  dy : 2 < g.val.dist o y
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  xy : x ≠ y

omit [DecidableEq α] in
theorem Frame.inj {o a b c z x y : α} (f : Frame g o a b c z x y) :
    Function.Injective (names o a b c z x y) :=
  name_inj (g.val.dist o) dist_self (dist_eq_one_iff_adj.mpr f.oa)
    (dist_eq_one_iff_adj.mpr f.ob) (dist_eq_one_iff_adj.mpr f.oc)
    f.dz f.dx f.dy f.ab f.ac f.bc f.xy

omit [DecidableEq α] in
theorem Frame.swap {o a b c z x y : α} (f : Frame g o a b c z x y) :
    Frame g o a c b z x y :=
  ⟨f.hit,f.oa,f.oc,f.ob,f.az,f.dz,f.dx,f.dy,f.ac,f.ab,f.bc.symm,f.xy⟩

theorem frame (edge : Clash g h) : ∃ o a b c z x y, Frame g o a b c z x y := by
  obtain ⟨o,s,hit,deg,_⟩ := witness edge
  obtain ⟨x,y,xy,dx,dy⟩ := different s edge.ne
  obtain ⟨z,dz⟩ := layerTwo g o x (by omega)
  obtain ⟨a,za,da⟩ := down (g := g) (o := o) (v := z) (by omega)
  have oa : g.val.Adj o a := dist_eq_one_iff_adj.mp (by omega)
  have ma : a ∈ g.val.neighborFinset o := by rw [mem_neighborFinset]; exact oa
  obtain ⟨b,c,bc,eq⟩ := Finset.card_eq_two.mp
    (show ((g.val.neighborFinset o).erase a).card = 2 from by
      rw [card_erase_of_mem ma, card_neighborFinset_eq_degree,deg])
  have mb : b ∈ (g.val.neighborFinset o).erase a := by simp [eq]
  have mc : c ∈ (g.val.neighborFinset o).erase a := by simp [eq]
  rw [mem_erase,mem_neighborFinset] at mb mc
  exact ⟨o,a,b,c,z,x,y,hit,oa,mb.2,mc.2,za.symm,dz,dx,dy,mb.1.symm,mc.1.symm,bc,xy⟩

theorem seven_le (edge : Clash g h) : 7 ≤ Fintype.card α := by
  obtain ⟨_,_,_,_,_,_,_,f⟩ := frame edge
  simpa using Fintype.card_le_of_injective _ f.inj

end OneEdge.Cut.Small

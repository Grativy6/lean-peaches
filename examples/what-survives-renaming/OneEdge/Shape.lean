import OneEdge.Small

/-! The only seven-vertex conflict up to relabeling. -/
namespace OneEdge.Cut.Small
open SimpleGraph Finset
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {g : World α}
variable {o a b c z x y : α}

theorem forcedTwo (lo : leafBit g = false) {v u w : α}
    (allow : ∀ i, g.val.Adj v i → i = u ∨ i = w) :
    g.val.degree v = 2 ∧ ∀ i, g.val.Adj v i ↔ i = u ∨ i = w := by
  have sub : g.val.neighborFinset v ⊆ {u,w} := by
    intro i hi
    rw [mem_neighborFinset] at hi
    simpa only [mem_insert, mem_singleton] using allow i hi
  have le : ({u,w} : Finset α).card ≤ 2 :=
    (card_insert_le u {w}).trans (by simp)
  have eq := eq_of_subset_of_card_le sub (le.trans (by
    rw [card_neighborFinset_eq_degree]; exact two g lo v))
  have ge := two g lo v
  refine ⟨le_antisymm ?_ ge, fun i => ?_⟩
  · rwa [← card_neighborFinset_eq_degree, eq]
  · rw [← mem_neighborFinset,eq,mem_insert,mem_singleton]

theorem filled {v u w r : α} (vu : g.val.Adj v u) (vw : g.val.Adj v w)
    (vr : g.val.Adj v r) (uw : u ≠ w) (ur : u ≠ r) (wr : w ≠ r) :
    ∀ i, g.val.Adj v i ↔ i = u ∨ i = w ∨ i = r := by
  have sub : ({u,w,r} : Finset α) ⊆ g.val.neighborFinset v := by
    intro i hi
    rw [mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree]
    simpa [uw,ur,wr] using three g v)
  intro i
  rw [← mem_neighborFinset,← eq,mem_insert,mem_insert,mem_singleton]

omit [DecidableEq α] in
theorem cover (f : Frame g o a b c z x y) (small : Fintype.card α ≤ 7) (i : α) :
    i = o ∨ i = a ∨ i = b ∨ i = c ∨ i = z ∨ i = x ∨ i = y := by
  have le := Fintype.card_le_of_injective _ f.inj
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.inj,le_antisymm le (by simpa using small)⟩
  obtain ⟨j,rfl⟩ := bij.2 i
  fin_cases j <;> simp [names]

omit [DecidableEq α] in
theorem far_exclude {u v : α} (near : g.val.dist o u ≤ 1) (far : 2 < g.val.dist o v) :
    ¬ g.val.Adj u v := by
  intro e
  have := oneStep e.symm o
  omega

theorem far_row (f : Frame g o a b c z x y) (small : Fintype.card α ≤ 7)
    (lo : leafBit g = false) {v w : α} (pair : (v = x ∧ w = y) ∨ (v = y ∧ w = x)) :
    ∀ i, g.val.Adj v i ↔ i = z ∨ i = w := by
  apply (forcedTwo lo (v := v) (u := z) (w := w) ?_).2
  intro i e
  have far : 2 < g.val.dist o v := by
    rcases pair with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact f.dx
    · exact f.dy
  have near : ¬ g.val.dist o i ≤ 1 := fun h => far_exclude h far e.symm
  have := cover f small i
  have da := dist_eq_one_iff_adj.mpr f.oa
  have db := dist_eq_one_iff_adj.mpr f.ob
  have dc := dist_eq_one_iff_adj.mpr f.oc
  have do' : g.val.dist o o = 0 := dist_self
  have ne := e.ne
  grind only

theorem end_row (f : Frame g o a b c z x y) (small : Fintype.card α ≤ 7)
    (lo : leafBit g = false) (miss : ¬ g.val.Adj a c) :
    g.val.degree c = 2 ∧ ∀ i, g.val.Adj c i ↔ i = o ∨ i = b := by
  have rx := far_row f small lo (v := x) (w := y) (Or.inl ⟨rfl,rfl⟩)
  have ry := far_row f small lo (v := y) (w := x) (Or.inr ⟨rfl,rfl⟩)
  have da := dist_eq_one_iff_adj.mpr f.oa
  have dc := dist_eq_one_iff_adj.mpr f.oc
  have dz := f.dz
  have dx := f.dx
  have dy := f.dy
  have rz := filled f.az.symm ((rx z).mpr (.inl rfl)).symm ((ry z).mpr (.inl rfl)).symm
    (by grind) (by grind) f.xy
  apply forcedTwo lo
  intro i e
  have := cover f small i
  have ei := e.symm
  have ne := e.ne
  have := f.ac
  specialize rx c
  specialize ry c
  specialize rz c
  grind only

theorem orient (f : Frame g o a b c z x y) (small : Fintype.card α ≤ 7)
    (lo : leafBit g = false) : g.val.Adj a b ∨ g.val.Adj a c := by
  by_contra bad
  obtain ⟨nb,nc⟩ := not_or.mp bad
  obtain ⟨dc,hc⟩ := end_row f small lo nc
  obtain ⟨db,hb⟩ := end_row f.swap small lo nb
  obtain ⟨w,_,unique⟩ := f.hit
  have e := unique b ⟨f.ob,c,(hb c).mpr (.inr rfl),dc⟩
  have q := unique c ⟨f.oc,b,(hc b).mpr (.inr rfl),db⟩
  exact f.bc (e.trans q.symm)

theorem shape (f : Frame g o a b c z x y) (small : Fintype.card α ≤ 7)
    (lo : leafBit g = false) (link : g.val.Adj a b) :
    Nonempty (Seven.net false true ≃g g.val) := by
  have da := dist_eq_one_iff_adj.mpr f.oa
  have db := dist_eq_one_iff_adj.mpr f.ob
  have dc := dist_eq_one_iff_adj.mpr f.oc
  have dz := f.dz
  have dx := f.dx
  have dy := f.dy
  have do' : g.val.dist o o = 0 := dist_self
  have ro := filled f.oa f.ob f.oc f.ab f.ac f.bc
  have ra := filled f.oa.symm link f.az (by grind) (by grind) (by grind)
  have nc : ¬ g.val.Adj a c := by rw [ra]; have := f.bc; grind
  obtain ⟨_,rc⟩ := end_row f small lo nc
  have rb := filled f.ob.symm link.symm ((rc b).mpr (.inr rfl)).symm
    f.oa.ne f.oc.ne f.ac
  have rx := far_row f small lo (v := x) (w := y) (Or.inl ⟨rfl,rfl⟩)
  have ry := far_row f small lo (v := y) (w := x) (Or.inr ⟨rfl,rfl⟩)
  have rz := filled f.az.symm ((rx z).mpr (.inl rfl)).symm ((ry z).mpr (.inl rfl)).symm
    (by grind) (by grind) f.xy
  let e : Fin 7 ≃ α := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.inj,le_antisymm (Fintype.card_le_of_injective _ f.inj) (by simpa using small)⟩)
  refine ⟨⟨e,?_⟩⟩
  intro i j
  change g.val.Adj (names o a b c z x y i) (e j) ↔ j ∈ Seven.lists false true i
  have eo : e 0 = o := rfl
  have ea : e 1 = a := rfl
  have eb : e 2 = b := rfl
  have ec : e 3 = c := rfl
  have ez : e 4 = z := rfl
  have ex : e 5 = x := rfl
  have ey : e 6 = y := rfl
  fin_cases i <;> simp only [names,ro,ra,rb,rc,rz,rx,ry,Seven.lists,
    mem_insert,mem_singleton,↓reduceIte,Bool.false_eq_true] <;>
    simp only [← eo,← ea,← eb,← ec,← ez,← ex,← ey,e.injective.eq_iff]

theorem unique_shape (act : Active g) (lo : leafBit g = false) (small : Fintype.card α ≤ 7) :
    Nonempty (Seven.net false true ≃g g.val) := by
  obtain ⟨h,edge⟩ := act
  obtain ⟨_,_,_,_,_,_,_,f⟩ := frame edge
  rcases orient f small lo with l | l
  · exact shape f small lo l
  · exact shape f.swap small lo l

end OneEdge.Cut.Small

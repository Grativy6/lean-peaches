import OneEdge.Shape

/-! Rigidity on small orders. A sufficient separation criterion on large orders. -/
namespace OneEdge.Cut
open SimpleGraph
open scoped Classical
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Any active graph can be replaced by a leafless one without changing its mask. -/
theorem representative {g : World α} (act : Active g) :
    ∃ h : World α, Active h ∧ leafBit h = false ∧
      ∀ b : World α → Bool, Valid 2 b → (leafBit g ^^ b g) = (leafBit h ^^ b h) := by
  by_cases eg : leafBit g = false
  · exact ⟨g,act,eg,fun _ _ => rfl⟩
  · have eg : leafBit g = true := by simpa using eg
    obtain ⟨h,e⟩ := act
    have no : leafBit h = false := by
      cases eh : leafBit h
      · rfl
      · exact (opposite e (eg.trans eh.symm)).elim
    exact ⟨h,⟨g,e.symm⟩,no,fun _ hb => constant_mask (by decide) hb (.inr e)⟩

theorem rigid (small : Fintype.card α ≤ 7) {g h : World α} (ag : Active g) (ah : Active h)
    {b : World α → Bool} (ok : Valid 2 b) :
    (leafBit g ^^ b g) = (leafBit h ^^ b h) := by
  obtain ⟨x,ax,lx,mx⟩ := representative ag
  obtain ⟨y,ay,ly,my⟩ := representative ah
  obtain ⟨i⟩ := Small.unique_shape ax lx small
  obtain ⟨j⟩ := Small.unique_shape ay ly small
  rw [mx b ok,my b ok]
  exact constant_mask (by decide) ok (.inl ⟨i.symm.trans j⟩)

theorem no_freedom (small : Fintype.card α ≤ 7) : ¬ Freedom α := by
  rintro ⟨g,h,ag,ah,free⟩
  obtain ⟨b,ok,bg,bh⟩ := free (leafBit g) (!(leafBit h))
  have e := rigid small ag ah ok
  rw [bg,bh] at e
  cases eg : leafBit g <;> cases eh : leafBit h <;> simp [eg,eh] at e

def CopyOf (A : Bool → World β) (g : World α) :=
  ∃ t, Nonempty ((A t).val ≃g g.val)

def ClosedPair (A : Bool → World β) :=
  ∀ t q, Clash (A t) q → ∃ u, q = A u

theorem closed_copies {A : Bool → World β} (closed : ClosedPair A)
    {g h : World α} (e : Clash g h) (c : CopyOf A g) : CopyOf A h := by
  obtain ⟨t,⟨i⟩⟩ := c
  have eq : pull i.toEquiv g = A t := by
    apply Subtype.ext
    apply SimpleGraph.ext
    funext x y
    exact propext i.map_adj_iff
  have cl := pull_clash i.toEquiv e
  rw [eq] at cl
  obtain ⟨u,hu⟩ := closed t _ cl
  have j := liftIso i.toEquiv h
  rw [hu] at j
  exact ⟨u,⟨j⟩⟩

/-- A closed pair and any conflict outside its isomorphism classes suffice. -/
theorem separate (A : Bool → World β) (closed : ClosedPair A) (edge : Clash (A false) (A true))
    {q r : World γ} (other : Clash q r) (out : ¬ CopyOf A q)
    (e : α ≃ β) (f : α ≃ γ) : Freedom α := by
  let g := pull e (A false)
  let h := pull f q
  have inside : CopyOf A g := ⟨false, ⟨(liftIso e _).symm⟩⟩
  have outside : ¬ CopyOf A h := by
    rintro ⟨t,⟨i⟩⟩
    exact out ⟨t,⟨i.trans (liftIso f q)⟩⟩
  refine ⟨g,h,⟨_,pull_clash e edge⟩,⟨_,pull_clash f other⟩,?_⟩
  intro a b
  let m (x : World α) := if CopyOf A x then leafBit g ^^ a else leafBit h ^^ b
  have const : ∀ x y : World α, Step 2 x y → m x = m y := by
    intro x y step
    have iff : CopyOf A x ↔ CopyOf A y := by
      rcases step with ⟨⟨i⟩⟩ | adj
      · constructor
        · rintro ⟨t,⟨j⟩⟩
          exact ⟨t,⟨j.trans i⟩⟩
        · rintro ⟨t,⟨j⟩⟩
          exact ⟨t,⟨j.trans i.symm⟩⟩
      · exact ⟨closed_copies closed adj, closed_copies closed adj.symm⟩
    simp only [m,iff]
  let mask : Block α 2 → Bool := Quot.lift m const
  have cancel : ∀ u v : Bool, (u ^^ (u ^^ v)) = v := by decide
  refine ⟨paintBlock mask,valid_paint (by decide) mask,?_,?_⟩
  · change (leafBit g ^^ m g) = a
    simp only [m,ite_eq_left inside,cancel]
  · change (leafBit h ^^ m h) = b
    simp only [m,ite_eq_right outside,cancel]

end OneEdge.Cut

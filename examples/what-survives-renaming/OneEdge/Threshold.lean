import OneEdge.Eight

/-!
# The first freedom after relabeling

Radius two, connected simple subcubic graphs on a fixed finite label set.
"Active" restricts attention to graphs involved in at least one conflict.
The quantifier over encoders still requires a decoder on the entire class.
-/
namespace OneEdge.Cut
open SimpleGraph
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The first order where two active worlds admit all four joint assignments,
with each assignment extended to a relabeling-invariant sufficient bit. -/
theorem freedom_iff (α : Type) [Fintype α] [DecidableEq α] :
    Freedom α ↔ 8 ≤ Fintype.card α := by
  constructor
  · intro free
    by_contra small
    exact no_freedom (by omega) free
  · intro big
    by_cases eq : Fintype.card α = 8
    · exact Eight.eight eq
    · exact Tail.large (Fintype.card α - 8) (by omega) (by omega)

/-- A conflict first appears at seven, one order earlier than freedom. -/
theorem active_iff (α : Type) [Fintype α] [DecidableEq α] :
    (∃ g : World α, Active g) ↔ 7 ≤ Fintype.card α := by
  constructor
  · rintro ⟨_,_,e⟩
    exact Small.seven_le e
  · intro big
    by_cases eq : Fintype.card α = 7
    · let e : α ≃ Seven.L := Fintype.equivOfCardEq (eq.trans (Fintype.card_fin 7).symm)
      exact ⟨_,_,pull_clash e (Seven.edge false)⟩
    · obtain ⟨g,_,ag,_⟩ := (freedom_iff α).mpr (by omega)
      exact ⟨g,ag⟩

def AllFour (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∃ b : World α → Bool, Valid 2 b ∧
    ∀ l m : Bool, ∃ g : World α, Active g ∧ leafBit g = l ∧ b g = m

theorem both_ends {b : World α → Bool} (ok : Valid 2 b) {g : World α} (act : Active g)
    (l : Bool) : ∃ h : World α, Active h ∧ leafBit h = l ∧
      (leafBit h ^^ b h) = (leafBit g ^^ b g) := by
  by_cases eq : leafBit g = l
  · exact ⟨g,act,eq,rfl⟩
  obtain ⟨h,e⟩ := act
  have atH : leafBit h = l :=
    (show ∀ x y z : Bool, x ≠ z → x ≠ y → y = z by decide) _ _ _ eq (opposite e)
  exact ⟨h,⟨g,e.symm⟩,atH,constant_mask (by decide) ok (.inr e.symm)⟩

/-- One single invariant sufficient encoder realizes every combination of
leaf status and sent bit on active graphs exactly from order eight onward. -/
theorem all_four_iff (α : Type) [Fintype α] [DecidableEq α] :
    AllFour α ↔ 8 ≤ Fintype.card α := by
  constructor
  · rintro ⟨b,ok,all⟩
    by_contra bad
    obtain ⟨g,ag,lg,bg⟩ := all false false
    obtain ⟨h,ah,lh,bh⟩ := all false true
    have e := rigid (by omega) ag ah ok
    rw [lg,bg,lh,bh] at e
    contradiction
  · intro big
    obtain ⟨g,h,ag,ah,chooseBits⟩ := (freedom_iff α).mpr big
    obtain ⟨b,ok,bg,bh⟩ := chooseBits (leafBit g) (!(leafBit h))
    refine ⟨b,ok,?_⟩
    intro l m
    by_cases eq : m = l
    · obtain ⟨x,ax,lx,par⟩ := both_ends ok ag l
      rw [bg,lx,Bool.xor_self] at par
      exact ⟨x,ax,lx,by cases l <;> cases e : b x <;> simp_all⟩
    · obtain ⟨x,ax,lx,par⟩ := both_ends ok ah l
      rw [bh,lx] at par
      have aux : ∀ a c d z : Bool, c ≠ a → (a ^^ d) = (z ^^ (!z)) → d = c := by decide
      exact ⟨x,ax,lx,aux _ _ _ _ eq par⟩

/-- At seven there is a single global orientation on all active graphs. -/
theorem one_orientation (small : Fintype.card α ≤ 7) {b : World α → Bool}
    (ok : Valid 2 b) : ∃ flip : Bool, ∀ g : World α, Active g →
      b g = (leafBit g ^^ flip) := by
  by_cases ex : ∃ g : World α, Active g
  · obtain ⟨x,ax⟩ := ex
    refine ⟨leafBit x ^^ b x,?_⟩
    intro g ag
    rw [rigid small ax ag ok]
    exact (show ∀ a c : Bool, c = (a ^^ (a ^^ c)) by decide) _ _
  · exact ⟨false,fun g h => (ex ⟨g,h⟩).elim⟩

theorem sharp (n : ℕ) :
    ((∃ g : World (Fin n), Active g) ↔ 7 ≤ n) ∧
    (Freedom (Fin n) ↔ 8 ≤ n) ∧ (AllFour (Fin n) ↔ 8 ≤ n) := by
  simpa using And.intro (active_iff (Fin n)) (And.intro (freedom_iff (Fin n)) (all_four_iff (Fin n)))

end OneEdge.Cut

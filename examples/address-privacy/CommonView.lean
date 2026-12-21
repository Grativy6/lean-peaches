import TwoViews

/- Deterministic information that both records can reproduce
   separately, with the final label fixed. This is a different
   question from what a reader with both records can recover. -/
namespace CommonView
open Blocks Arrival
variable {k n : Nat}

def constant (B C : Layout k n) (a : Fin k) :=
  ∀ (f g : Nat → Bool), (∀ t, t≤n → f (B.site t a) = g (C.site t a)) →
    ∀ t, t≤n → f (B.site t a) = f (B.site 0 a)

theorem common {β : Type} {B C : Layout k n} {a : Fin k}
    (cover : ∀ t, t<n → B.edge t=a ∨ C.edge t=a) (f g : Nat → β)
    (agree : ∀ t, t≤n → f (B.site t a) = g (C.site t a)) :
    ∀ t, t≤n → f (B.site t a) = f (B.site 0 a) := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro p
    have prev := ih (by omega)
    rcases cover t p with h|h
    · rwa [← (neighbor _ _ p).mpr h]
    rw [agree _ p,← (neighbor _ _ p).mpr h,← agree _ (by omega),prev]

def later (B : Layout k n) (a : Fin k) (i z : Nat) := decide (B.site i a < z)

theorem boundary {B : Layout k n} {a} {i t} (m : t≤n) (l : i<n) (h : B.edge i ≠ a) :
    later B a i (B.site t a) = decide (i<t) := by
  by_cases e : i<t
  · have v := rises B l (Ne.symm h)
    have u : B.site (i+1) a ≤ B.site t a := by
      by_cases z : i+1=t
      · rw [z];exact Nat.le_refl _
      exact crosses B (by omega) m a a
    simp [later,e,show B.site i a < B.site t a by omega]
  have u : B.site t a ≤ B.site i a := by
    by_cases z : t=i
    · rw [z];exact Nat.le_refl _
    exact crosses B (by omega) (by omega) a a
  simp [later,e,Nat.not_lt_of_ge u]

theorem common_iff (B C : Layout k n) (a : Fin k) :
    constant B C a ↔ ∀ t, t<n → B.edge t=a ∨ C.edge t=a := by
  constructor
  · intro h i l
    by_cases x : B.edge i=a
    · exact Or.inl x
    right
    apply Classical.byContradiction
    intro y
    have v := h (later B a i) (later C a i)
      (fun t m => (boundary m l x).trans (boundary m l y).symm) (i+1) l
    rw [boundary l l x,boundary (Nat.zero_le _) l x] at v
    simp at v
  · intro g
    exact fun f v h => common g f v h

theorem both (hk : 4≤k) (q : Nat) :
    let p := Alternation.valid hk (2*q)
    let r := ReversePlan.allowed p
    let B := Compact.layout (show 2≤k by omega) p
    let C := Compact.layout (show 2≤k by omega) r
    Reading.combined B C ∧ constant B C (Alternation.hi hk) ∧
      constant B C (Alternation.lo hk) := by
  dsimp only
  have g := (TwoViews.cost_452 hk q).2
  refine ⟨(Reading.joint_iff _ _).mpr (fun t h => Ne.symm (g t h)),
    (common_iff _ _ _).mpr ?_,(common_iff _ _ _).mpr ?_⟩
  all_goals
    intro t l
    simp only [Compact.layout,ReversePlan.rev,Alternation.alternate]
    split <;> split <;> omega

end CommonView

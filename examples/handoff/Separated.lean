import QuestionCost

/-!
# If equality is ruled out by the model

A small refinement for the initial example. For the actual geometry assume
that the two possible eighth distances differ. The general theorem does
not assume this. Merely seeing a nonzero eighth value is insufficient.
-/

noncomputable section
open HiddenSimplex
open EightReadings (Packet)
open GeometricParity (edges Table)

namespace WhichQuestion

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A reliable two-bit transport of the original values was proved in Tags.
Here the original payload itself also distinguishes the two labels. -/
noncomputable def chooseSource (u : Packet) : Bool :=
  if u = roots (squares false (first_six u)) then false else true

theorem distinguish (z : Fin 4 → ℤ) (p : Mark 4 → E)
    (h : original z false p ≠ original z true p) (b : Bool) :
    chooseSource (original z b p) = b := by
  rw [chooseSource,read_table,← actual z false p]
  cases b
  · exact if_pos rfl
  · exact if_neg (Ne.symm h)

def Separated (z : Fin 4 → ℤ) (n : ℕ) : Prop :=
  ∃ (write : Bool → Table → Packet → Bits n) (read : Bits n → Packet → Bool × Table × Packet),
    ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (b : Bool) (p : Mark 4 → X) (v : Packet) (seen : Bits n),
      original z false p ≠ original z true p →
      Arrives (original z b p) (write b (edges p) (original z b p)) v seen →
      read seen v = (b,edges p,original z b p)

theorem separated_price (z : Fin 4 → ℤ) : IsLeast {n | Separated z n} 2 := by
  constructor
  · obtain ⟨write,get,h⟩ := numbers_two z
    refine ⟨write, fun t v => (chooseSource (get t v),first_six (get t v),get t v),?_⟩
    intro X _ _ b p v t sep near
    have eq : get t v = original z b p := h b p v t near
    dsimp only
    rw [eq, distinguish z p sep, read_table]
  · rintro m ⟨write,get,h⟩
    by_contra! small
    let a := write false (edges left) (original z false left)
    let b := write true (edges left) (original z true left)
    have ha := h false left (original z true left) a (different_last z)
      (.inl ⟨rfl,cross_near z true false left⟩)
    have flip : OneFlip a b := by
      intro i j _ _
      exact Fin.ext (by omega)
    have hb := h true left (original z true left) a (different_last z) (.inr ⟨rfl,flip⟩)
    exact Bool.false_ne_true (congrArg Prod.fst (ha.symm.trans hb))

end WhichQuestion

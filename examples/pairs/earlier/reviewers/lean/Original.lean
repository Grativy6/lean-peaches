import Even
import Triangle
namespace Repair
abbrev Report := Triangle.Rel Bool
def agrees (p q r : Report) (g : Bits) :=
  Triangle.Rule p (g 0) ∧ Triangle.Rule q (g 1) ∧ Triangle.Rule r (g 2)
def failure (p q r : Report) :=
  Triangle.Local Bool p q r ∧ ¬Triangle.Fits Bool p q r
def priced (p q r : Report) :=
  ∃ g, agrees p q r g ∧ prefixBit g 3=true ∧
    ∀ k, repairable 3 g allOpen k ↔ 3≤k

theorem triangle_price (p q r : Report) : failure p q r ↔ priced p q r := by
  have alter (g : Bits) : prefixBit g 3=xor (xor (g 0) (g 1)) (g 2) := by
    simp [prefixBit]
  constructor
  · intro bad
    obtain ⟨a,b,c,A,B,C,D⟩ := (Triangle.obstruction_law p q r).mp bad
    let g : Bits := fun j => if j=0 then a else if j=1 then b else c
    have O : prefixBit g 3=true := by rw [alter];exact D
    exact ⟨g,⟨A,B,C⟩,O,fun k => three 3 g k (by decide) O⟩
  · rintro ⟨g,⟨A,B,C⟩,O,_⟩
    rw [alter] at O
    exact (Triangle.obstruction_law p q r).mpr ⟨g 0,g 1,g 2,A,B,C,O⟩

/-- In the toggled coordinates specify a single exceptional ordered pair. -/
def singleOnly (n : Nat) (s : Stock) (j : Nat) (u : Bool) :=
  j<n ∧ s j u=true ∧ ∀ i<n, ∀ x, s i x=true → i=j ∧ x=u

theorem rigid (n : Nat) (s : Stock) (j : Nat) (u : Bool) (H : singleOnly n s j u) :
    seated n s ∧ (∀ w, Walk n true s w → ∀ i≤n, w i=jump j u i) ∧ ¬full n true s := by
  obtain ⟨J,U,D⟩ := H
  refine ⟨⟨_,single J U⟩,?_,?_⟩
  · rintro w ⟨E,T⟩ i I
    obtain ⟨a,_,A,X⟩ := exit_at T (Nat.zero_le n) (Nat.le_refl n)
      (by rw [E];cases w 0 <;> decide)
    have first := (D a A _ X).2
    have last : w n=(!u) := by simp [E,first]
    unfold jump
    split
    next L =>
      apply Decidable.byContradiction
      intro bad
      obtain ⟨b,_,B,Y⟩ := exit_at T (Nat.zero_le i) I (by rw [first];exact Ne.symm bad)
      have := D b (by omega) _ Y
      omega
    next L =>
      apply Decidable.byContradiction
      intro bad
      obtain ⟨b,R,B,Y⟩ := exit_at T I (Nat.le_refl n) (by rwa [last])
      have := D b B _ Y
      omega
  · intro F
    obtain ⟨a,A,⟨_,X⟩|⟨_,X⟩⟩ := (full_iff n s).mp F j J u
    · have := D a A _ X;omega
    · have := D a A _ X;omega
end Repair

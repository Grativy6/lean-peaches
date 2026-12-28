import Exclusions
namespace Clues
open TwoCovers ThreeCovers

def anyActual (m h s : Nat) (p : Mask) :=
  ∀ b<m, p b=true → persists false m h s b p

def part (d : Nat) (f : Album) (u : Mask) : Mask :=
  Keep d (fun i j => !u i || f i j) d
def allProper (e : Bool) (m d h s a : Nat) (f : Album) :=
  sole m d a f ∧ ∀ u : Mask, (∃ i<d,u i=false) →
    persists e m h s a (part d f u)

variable {m d h s a : Nat} {p : Mask}
theorem universal (A : a<m) (real : p a=true) :
    persists true m h s a p ↔ anyActual m h s p := by
  constructor
  · intro H b _ _ q L _
    exact H q L (Or.inl rfl)
  · intro H q L _
    have cost : h ≤ Width m p := by
      have e := (persists_iff A real).mp (H _ A real)
      have w := weak e 0 (Nat.zero_le _)
      have := apart m p s a 0
      omega
    obtain ⟨b,I,X,Y⟩ := find L cost
    exact H b I X q L (Or.inr Y)

theorem more {e : Bool} {p q : Mask} (H : persists e m h s a p)
    (sub : ∀ j<m, p j=true → q j=true) : persists e m h s a q := by
  intro w L E i I
  obtain ⟨j,k,⟨J,P⟩,⟨K,Q⟩,D⟩ := H w L E i I
  have lift (x : Nat) (X : x<m) (T : onBit (after p w x)) : Accept m (after q w) x :=
    ⟨X,Bool.and_eq_true_iff.mpr ⟨sub _ X (Bool.and_eq_true_iff.mp T).1,(Bool.and_eq_true_iff.mp T).2⟩⟩
  exact ⟨j,k,lift _ J P,lift _ K Q,D⟩

theorem all_part (e : Bool) (m d h s a : Nat) (f : Album) :
    resilient e m d h s a f ↔ allProper e m d h s a f := by
  constructor
  · rintro ⟨S,H⟩
    refine ⟨S,?_⟩
    rintro u ⟨i,I,X⟩
    apply more (H i I)
    intro j _ T
    unfold part
    apply (all_iff ..).mpr
    intro t L
    by_cases z : t=i
    · simp [z,X]
    · simp [(keep_iff ..).mp T t L z]
  · rintro ⟨S,H⟩
    refine ⟨S,?_⟩
    intro i I
    apply more (H (fun t => decide (t≠i)) ⟨i,I,by simp⟩)
    intro j _ T
    apply (keep_iff ..).mpr
    intro t L z
    have := (all_iff d (fun k l => !(decide (k≠i)) || f k l) j).mp T t L
    simpa [z] using this

def sevenMask : Mask := fun j => decide (j=0 ∨ j=1 ∨ j=3 ∨ j=4 ∨ j=6)
theorem split_example :
    persists false 7 2 0 0 sevenMask ∧ ¬persists true 7 2 0 0 sevenMask := by
  rw [persists_iff (by decide : 0<7) (by decide : sevenMask 0=true),
      persists_iff (by decide : 0<7) (by decide : sevenMask 0=true)]
  constructor
  · change safe 7 2 0 0 sevenMask
    intro i I
    have f : ∀ j : Fin 8, 2 ≤ diff 7 sevenMask 0 0 j.val := by decide
    exact f ⟨i,by omega⟩
  · intro H
    have u : strong 7 2 0 0 sevenMask := H
    exact (by decide : ¬ 2≤Width 7 (matchesAt sevenMask 0 0 4)) (u.2 4 (by decide))
end Clues

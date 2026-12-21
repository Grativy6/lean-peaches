import CommonView

/- A single extra symbol depending only on time. Every join
   identifies consecutive times for one label. This forces any
   sufficient binary signal to alternate. -/
namespace Tick
open Blocks Arrival

variable {k n : Nat}

def enough {β : Type} (B : Layout k n) (signal : Nat → β) :=
  ∃ f : Nat → β → Nat, ∀ i, i≤n → ∀ a, f (B.site i a) (signal i)=i

theorem adjacent (hk : 2≤k) {B : Layout k n} {i j a b}
    (l : i≤n) (r : j≤n) (e : B.site i a=B.site j b) : j≤i+1 := by
  apply Nat.le_of_not_gt
  intro gap
  have g := distinct B l r e
  subst b
  have v := (Arrival.compare B a (by omega) r).mp e
  have h := spaced B hk i (by omega)
  exact h ((v i (by omega) (by omega)).trans (v (i+1) (by omega) (by omega)).symm)

theorem gap_iff {β : Type} (hk : 2≤k) (B : Layout k n) (signal : Nat → β) :
    enough B signal ↔ ∀ i, i<n → signal i ≠ signal (i+1) := by
  constructor
  · rintro ⟨f,p⟩ i l same
    have v := p i (by omega) (B.edge i)
    rw [← B.contact i l,same,p _ l] at v
    omega
  · intro h
    classical
    let holds := fun z y t => t≤n ∧ signal t=y ∧ ∃ a, B.site t a=z
    let f := fun z y => if w : ∃ i, holds z y i then Classical.choose w else 0
    refine ⟨f,?_⟩
    intro i p a
    have q : ∃ j, holds (B.site i a) (signal i) j := ⟨i,p,rfl,a,rfl⟩
    obtain ⟨l,r,b,e⟩ := Classical.choose_spec q
    apply (dite_eq_left q).trans
    let j := Classical.choose q
    have u : i≤j+1 := adjacent hk l p e
    have v : j≤i+1 := adjacent hk p l e.symm
    change signal j=signal i at r
    change j=i
    by_cases early : i<j
    · have neq := h i (by change j≤n at l;omega)
      exact (neq (r.symm.trans (congrArg signal (show j=i+1 by omega)))).elim
    by_cases late : j<i
    · have neq := h j (by omega)
      exact (neq (r.trans (congrArg signal (show i=j+1 by omega)))).elim
    omega

def parity (t : Nat) : Fin 2 := ⟨t%2,by omega⟩

theorem one_bit (hk : 2≤k) (B : Layout k n) : enough B parity := by
  apply (gap_iff hk B _).mpr
  intro i h e
  have g := congrArg Fin.val e
  simp only [parity] at g
  omega

theorem forced (hk : 2≤k) (B : Layout k n) (signal : Nat → Fin 2) (h : enough B signal)
    {i} (p : i≤n) :
    (signal i).val = ((signal 0).val+i)%2 := by
  induction i with
  | zero =>
    have b := (signal 0).isLt
    exact (Nat.mod_eq_of_lt b).symm
  | succ i ih =>
    have v := (gap_iff hk B _).mp h i p
    have u : (signal i).val ≠ (signal (i+1)).val := fun e => v (Fin.ext e)
    have q := ih (by omega)
    omega

end Tick

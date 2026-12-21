import Photographs

/- Spend one short, fixed-width signal alongside the two addresses.
   The signal can depend on the two clocks alone. The recipient sees
   both addresses produced with the same layout for the same message. -/
namespace Packet
open Blocks ClockPair

variable {k n m : Nat}

def separates (B : Layout k n) (signal : Nat → Nat → Fin m) :=
  ∀ a r f i j, legal n r f → legal n i j →
    B.site r a=B.site i a → B.site f a=B.site j a →
    signal r f=signal i j → r=i ∧ f=j

def possible (B : Layout k n) (m : Nat) :=
  ∃ signal : Nat → Nat → Fin m, separates B signal

theorem decoder (B : Layout k n) (signal : Nat → Nat → Fin m) :
    separates B signal ↔
      ∃ get : Nat → Nat → Fin m → Nat × Nat, ∀ a r f, legal n r f →
        get (B.site r a) (B.site f a) (signal r f)=(r,f) := by
  constructor
  · intro h
    classical
    let matchPair := fun x y z (v : Nat × Nat) =>
      legal n v.1 v.2 ∧ ∃ a, B.site v.1 a=x ∧ B.site v.2 a=y ∧ signal v.1 v.2=z
    let get := fun x y z =>
      if w : ∃ v, matchPair x y z v then Classical.choose w else (0,0)
    refine ⟨get,?_⟩
    intro a r f p
    have w : ∃ v, matchPair (B.site r a) (B.site f a) (signal r f) v :=
      ⟨(r,f),p,a,rfl,rfl,rfl⟩
    obtain ⟨q,b,x,y,z⟩ := Classical.choose_spec w
    have e := distinct B q.1 p.1 x
    subst b
    exact (dite_eq_left w).trans (Prod.ext_iff.mpr (h a _ _ _ _ q p x y z))
  · rintro ⟨get,h⟩ a r f i j p q x y e
    have g := h a r f p
    rw [x,y,e,h a i j q] at g
    exact Prod.mk.inj g.symm

def four (r f : Nat) : Fin 4 := ⟨r%2+2*(f%2),by omega⟩

theorem two_bits (hk : 2≤k) (B : Layout k n) : separates B four := by
  intro a r f i j p q x y e
  have u := Tick.adjacent hk p.1 q.1 x
  have v := Tick.adjacent hk q.1 p.1 x.symm
  have l := Nat.le_trans p.2.1 p.1
  have t := Nat.le_trans q.2.1 q.1
  have s := Tick.adjacent hk l t y
  have w := Tick.adjacent hk t l y.symm
  have g := congrArg Fin.val e
  simp only [four] at g
  omega

def repeated (B : Layout k n) :=
  ∃ i j, 0<i ∧ i<j ∧ j<n ∧ B.edge i=B.edge j

def three (r f : Nat) : Fin 3 := ⟨(r+f)%3,by omega⟩

theorem triple (hk : 2≤k) (B : Layout k n) (once : ¬ repeated B) :
    separates B three := by
  intro a r f i j p q x y e
  obtain ⟨rp,fp,sp⟩ := p
  obtain ⟨ri,fi,si⟩ := q
  have v := Tick.adjacent hk rp ri x
  have w := Tick.adjacent hk ri rp x.symm
  have h := Tick.adjacent hk (Nat.le_trans fp rp) (Nat.le_trans fi ri) y
  have u := Tick.adjacent hk (Nat.le_trans fi ri) (Nat.le_trans fp rp) y.symm
  have g := congrArg Fin.val e
  simp only [three] at g
  by_cases eq : r=i
  · omega
  exfalso
  apply once
  by_cases before : r<i
  · have m := (Arrival.compare B a (by omega : r≤i) ri).mp x r (Nat.le_refl _) before
    have l := (Arrival.compare B a (by omega : j≤f) (by omega)).mp y.symm j
      (Nat.le_refl _) (by omega)
    exact ⟨j,r,by omega,by omega,by omega,l.trans m.symm⟩
  · have m := (Arrival.compare B a (by omega : i≤r) rp).mp x.symm i (Nat.le_refl _) (by omega)
    have l := (Arrival.compare B a (by omega : f≤j) (by omega)).mp y f
      (Nat.le_refl _) (by omega)
    exact ⟨f,i,by omega,by omega,by omega,l.trans m.symm⟩

end Packet

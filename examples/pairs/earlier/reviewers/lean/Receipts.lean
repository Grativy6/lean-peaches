import Price
import SameB
import Triangle
namespace Repair

def value (x : Bool) := if x then 1 else 0
def stitches (d : Nat) (y : Bool) (e : Nat) (x : Bool) :=
  ∃ a b, Fusion.CheckOffer d (value y) (Fusion.Pack e (value x)) a b
def checked (n : Nat) (g : Bits) (s : Stock) (date : Nat → Nat) (x y : Bits) :=
  x n=x 0 ∧ date n=date 0 ∧ ∀ i<n, allowed g s i (x i) (y i) ∧
    stitches (date i) (y i) (date (i+1)) (x (i+1))
def joined (n : Nat) (g : Bits) (s : Stock) (date : Nat → Nat) (x y : Bits) :=
  Draw n g s x ∧ (∀ i≤n, date i=date 0) ∧ ∀ i<n, y i=x (i+1)
def witnessed (n : Nat) (g : Bits) (s : Stock) :=
  ∀ i<n, ∀ u v, allowed g s i u v → ∃ date x y, checked n g s date x y ∧ x i=u ∧ y i=v

theorem link (d : Nat) (y : Bool) (e : Nat) (x : Bool) :
    stitches d y e x ↔ d=e ∧ y=x := by
  constructor
  · rintro ⟨a,b,h⟩
    have k : d=e ∧ value y=value x := ((Fusion.offer_law d _ e _ a b).mp h).1
    cases x <;> cases y <;> simp [value] at k ⊢ <;> assumption
  · rintro ⟨rfl,rfl⟩
    exact ⟨d,value y,(Fusion.offer_law ..).mpr ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem chain_iff (n : Nat) (g : Bits) (s : Stock) (date : Nat → Nat) (x y : Bits) :
    checked n g s date x y ↔ joined n g s date x y := by
  constructor
  · rintro ⟨c,_,H⟩
    have step (i : Nat) (I : i<n) := (link ..).mp (H i I).2
    refine ⟨⟨c,fun i I => ?_⟩,?_,fun i I => (step i I).2⟩
    · rw [← (step i I).2]
      exact (H i I).1
    · intro j J
      induction j with
      | zero => rfl
      | succ j ih => exact (step j J).1.symm.trans (ih (by omega))
  · rintro ⟨⟨c,F⟩,D,E⟩
    refine ⟨c,D n (by omega),?_⟩
    intro i I
    rw [E i I]
    exact ⟨F i I,(link ..).mpr ⟨(D i (by omega)).trans (D (i+1) I).symm,rfl⟩⟩

theorem witness_iff (n : Nat) (g : Bits) (s : Stock) :
    witnessed n g s ↔ Supports n g s := by
  constructor
  · intro H i I x y A
    obtain ⟨d,u,v,C,U,V⟩ := H i I x y A
    obtain ⟨W,_,E⟩ := (chain_iff ..).mp C
    exact ⟨u,W,U,(E _ I).symm.trans V⟩
  · intro H i I x y A
    obtain ⟨w,W,U,V⟩ := H i I x y A
    exact ⟨fun _ => 0,w,fun j => w (j+1),(chain_iff ..).mpr ⟨W,fun _ _ => rfl,fun _ _ => rfl⟩,U,V⟩

def allOpen : Stock := fun _ _ => true
def sealed : Stock := fun _ _ => false
theorem three (n : Nat) (g : Bits) (k : Nat) (N : 3≤n) (O : prefixBit g n=true) :
    repairable n g allOpen k ↔ 3≤k := by
  rw [price (by omega) O]
  exact ⟨fun e => e.elim And.right (fun h => by omega),
    fun h => Or.inl ⟨⟨0,1,2,false,by omega,by omega,by omega,rfl,rfl,rfl⟩,h⟩⟩

theorem obstruction (n : Nat) (g : Bits) (s : Stock) (N : 0<n) (O : prefixBit g n=true) :
    witnessed n g s ↔ trio n (labels g s) ∨ box n (labels g s) := by
  rw [witness_iff,recode,O,complete_iff N]
end Repair

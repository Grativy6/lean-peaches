import MeetingBits
noncomputable section
namespace Fold
open Stripes Stripes.Lifted Stripes.Center Stripes.Reentry Stripes.Moments Stripes.Run

variable {A a n r x y C D W E F V : Nat}

def ample (n W : Nat) :=
  ∃ c d : Nat, 2*n+16≤c ∧ 2*d≤c+2 ∧ 2≤W ∧ W-2=c-d

/- P h i j reads signal i and signal j as equal at level h.
   Signals 0 to 4 are zero, old, old plus the linear correction, new
   at the old word and new at the new word. -/
def signal (a n r x y W V : Nat) :=
  family a ∧ r<2 ∧ 40≤n ∧ ample n W ∧ ample n V ∧
  ∃ P : ℤ → ℕ → ℕ → Prop,
   (∀ h i j, P h i j → P h j i) ∧ (∀ h i j l, P h i j → P h j l → P h i l) ∧
   (∀ g h i j, g≤h → P h i j → P g i j) ∧
   P ((W:ℤ)-2) 1 0 ∧ P ((V:ℤ)-2) 4 0 ∧ P ((n:ℤ)+3) 3 2 ∧
   (∀ h, P h 1 2 ↔ h≤(n:ℤ)+rate a r) ∧
   ∀ e : Nat, 1≤e → (P ((e:ℤ)-2) 3 4 ↔ y%2^e=x%2^e)

def agree (x y j : Nat) := x%2^j=y%2^j ∧ x%2^(j+1)≠y%2^(j+1)

theorem boundary (read : signal a n r x y W V) :
    shared a r n < W ∧ shared a r n < V ∧ agree x y (shared a r n) := by
  obtain ⟨_,_,old,⟨c,d,big,low,w,rw⟩,⟨f,e,huge,price,v,rv⟩,
    P,swap,step,reduce,i,j,p,charge,compare⟩ := read
  have b : (shared a r n:ℤ)=(n:ℤ)+rate a r+2 ∧ n≤shared a r n ∧ shared a r n≤n+4 := by
    unfold shared rate
    split_ifs <;> omega
  have transfer (h : ℤ) (l : h≤(n:ℤ)+3) : P h 3 4 ↔ h≤(n:ℤ)+rate a r := by
    have u := reduce h _ _ _ (by omega) i
    have t := reduce h _ _ _ (by omega) j
    have z := reduce h _ _ _ l p
    have link := step h _ _ _ u (swap h _ _ t)
    constructor
    · intro m
      exact (charge h).mp (step h _ _ _ (step h _ _ _ link (swap h _ _ m)) z)
    · intro m
      exact step h _ _ _ (step h _ _ _ z (swap h _ _ ((charge h).mpr m))) link
  refine ⟨by omega,by omega,?_,?_⟩
  · exact ((compare _ (by omega : 1≤shared a r n)).mp
      ((transfer _ (by omega)).mpr (by omega))).symm
  · intro eq
    have bad := (transfer _ (by omega : (↑(shared a r n+1 : Nat):ℤ)-2≤(n:ℤ)+3)).mp
      ((compare _ (by omega)).mpr eq.symm)
    omega

def stage (A n x y i : Nat) : ℚ :=
  if i=0 then 0 else if i=1 then moment A x 1 else
  if i=2 then moment A x 1-2^n*moment A x 2 else
  if i=3 then moment (A+2^n) x 1 else moment (A+2^n) y 1

theorem data (p : Prefix A a n) (bit : r<2)
    (h : Row A (start a r) (rate a r) x C D W)
    (k : Row (A+2^n) (start a r) (rate a r) y E F V) : signal a n r x y W V := by
  have big := p.extra
  have l := h.toChoice.prices
  have m := k.toChoice.prices
  have co := h.toChoice.large
  have cn := (Nat.le_add_right A (2^n)).trans k.toChoice.large
  have t := p.info bit
  refine ⟨p.base,bit,p.old,⟨C,D,by omega,by omega,by omega,by omega⟩,
    ⟨E,F,by omega,by omega,by omega,by omega⟩,
    fun e i j => High (stage A n x y i-stage A n x y j) e,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e i j near
    rw [← neg_sub]
    exact High.neg near
  · intro e i j k a1 a2
    simpa using High.add a1 a2
  · exact fun _ _ _ _ le u => High.of_le u le
  · simpa [stage] using h.high
  · simpa [stage] using k.high
  · simpa [stage,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using p.taylor x
  · intro q
    have power : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
    have known := power.mul ((p.both bit).2 x h.same)
    have e : Exact (stage A n x y 1-stage A n x y 2) ((n:ℤ)+rate a r) := by
      simpa [stage] using known
    exact ⟨e.le,fun u => e.high.of_le u⟩
  · intro e pos
    have same := parity_of_mod (by decide : 1 ≤ 19) (k.same.trans h.same.symm)
    have test := p.next.dominant.precision same pos
    rw [show (e:ℤ)+1-↑(3:ℕ)=e-2 by omega] at test
    simpa [stage] using test

end Fold

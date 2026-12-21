import Binning

/- Count pairs of actual final addresses. Each index names one
   equivalence class of the 137 reachable clock pairs. -/
namespace Photographs
open Binning Triangle ClockPair

def names (B : Blocks.Layout 17 16) (serial : Nat → Nat → Nat) (N : Nat) :=
  (∀ r f i j, legal 16 r f → legal 16 i j →
    ((B.site r 13,B.site f 13)=(B.site i 13,B.site j 13) ↔ serial r f=serial i j)) ∧
  ∀ z, (∃ r f, legal 16 r f ∧ serial r f=z) ↔ z<N

def quiet (r f : Nat) := rank (bin 1 r) (bin 1 f)
def joined (r f : Nat) := rank (bin 0 r+1) (bin 0 f+1)-1

theorem thirty_seven : names first quiet 37 := by
  have q : ∀ r f, legal 16 r f → legal 8 (bin 1 r) (bin 1 f) :=
    fun r f h => (image_one _ _).mp ⟨_,_,h,rfl,rfl⟩
  constructor
  · intro r f i j a b
    rw [pair first_13 a b]
    exact ⟨fun ⟨x,y⟩ => by rw [quiet,quiet,x,y],unique (q _ _ a) (q _ _ b)⟩
  intro z
  constructor
  · rintro ⟨r,f,p,rfl⟩
    exact within (q _ _ p)
  · intro h
    obtain ⟨i,j,p,e⟩ := every (n:=8) (z:=z) h
    obtain ⟨r,f,v,x,y⟩ := (image_one i j).mpr p
    exact ⟨_,_,v,by rw [quiet,x,y,e]⟩

theorem plus_one {r f} (p : legal 16 r f) :
    legal 9 (bin 0 r+1) (bin 0 f+1) ∧ rank (bin 0 r+1) (bin 0 f+1)=joined r f+1 := by
  have q := (image_zero _ _).mp ⟨r,f,p,rfl,rfl⟩
  unfold legal joined rank
  omega

theorem forty_five : names second joined 45 := by
  constructor
  · intro r f i j a b
    rw [pair second_13 a b]
    constructor
    · rintro ⟨x,y⟩
      rw [joined,joined,x,y]
    intro e
    obtain ⟨p,u⟩ := plus_one a
    obtain ⟨q,v⟩ := plus_one b
    have h := unique p q (u.trans ((congrArg Nat.succ e).trans v.symm))
    omega
  intro z
  constructor
  · rintro ⟨r,f,p,e⟩
    obtain ⟨q,u⟩ := plus_one p
    have b : rank (bin 0 r+1) (bin 0 f+1) < 46 := within q
    omega
  · intro h
    obtain ⟨i,j,⟨a,b,c⟩,e⟩ := every (n:=9) (z:=z+1) (show z+1<46 by omega)
    have v : 0<j := by
      apply Nat.lt_of_not_ge
      intro w
      have eq : j=0 := by omega
      rw [eq,c eq] at e
      have p : rank 0 0=0 := rfl
      omega
    obtain ⟨r,f,p,l,u⟩ := (image_zero (i-1) (j-1)).mpr (by omega)
    refine ⟨r,f,p,?_⟩
    rw [joined,show bin 0 r+1=i by omega,show bin 0 f+1=j by omega,e]
    omega

/-- A concrete rectangle where both readings agree. -/
theorem fourfold {r f} (a : r=4 ∨ r=5) (b : f=2 ∨ f=3) :
    legal 16 r f ∧
    (second.site r 13,second.site f 13)=(second.site 4 13,second.site 2 13) := by
  have p : legal 16 r f := by unfold legal;omega
  have q : legal 16 4 2 := by unfold legal;omega
  refine ⟨p,(pair second_13 p q).mpr ?_⟩
  unfold bin
  omega

end Photographs

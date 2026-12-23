import SeedOrders
import ChildPrice

noncomputable section
namespace Stripes.Seeds
open Polynomial Center Density Frequency Moments Window.Settling

variable {k a d h e s : ℕ}

def cutoff (k d : ℕ) := min k (tri (d+1))
def localPoly (k a d : ℕ) := onDisk a d (segment k (cutoff k d))

/-- On a seed, the first nonzero order is known from the second
    moment and the removed product content. -/
def content (k a d : ℕ) :=
  ((totalCost a d (cutoff k d):ℤ)+d+padicValRat 2 (moment a k 2)).toNat

def Pays (k a d : ℕ) : Prop :=
  ¬(2:ℤ)^(content k a d+2) ∣ (localPoly k a d).eval 1

theorem read_content (old : 4 ≤ d) (seed : Seed k a d) :
    Layer (localPoly k a d) (content k a d) 2 := by
  obtain ⟨_,_,_,first,_⟩ := turn_data old seed.1 seed.2.2
  obtain ⟨h,s,_,main,total,_,_,part⟩ := first.exact
  rw [seed.2.1] at main
  have price := (exact_unscale ((part 2 (by decide) (by decide)).top (coeff_top main))).eq
  have same : content k a d=h := by
    rw [content,cutoff,total,price]
    omega
  rw [same]
  exact main

theorem child_sizes (old : 4 ≤ d) (seed : Seed k a d) :
    degree2 (onDisk 0 1 (localPoly k a d))=0 ∧
    degree2 (onDisk 1 1 (localPoly k a d))+1=symbol k (a+2^d) (d+1) := by
  have lo := seed.1
  have left : a < 2^(d+1) := by rw [pow_succ];omega
  have right : a+2^d < 2^(d+1) := by rw [pow_succ];omega
  obtain ⟨low,_⟩ := turn_data old lo seed.2.2
  have small := past_tri old
  obtain ⟨hl,ml,layerL,_,countL⟩ := Moments.short left (le_refl _) k
  obtain ⟨hr,mr,layerR,_,countR⟩ := Moments.short right (le_refl _) k
  have sl : samples (min k (tri (d+1))) a (d+1)=1 := by
    rw [samples,ite_eq_left low,rank,Nat.div_eq_of_lt (by rw [pow_succ];omega)]
  have sr : samples (min k (tri (d+1))) (a+2^d) (d+1)=0 := by
    rw [samples,ite_eq_right (by omega)]
  rw [seed.2.2,sl] at countL
  rw [sr] at countR
  rw [localPoly,cutoff,nesting,nesting,mul_zero,add_zero,mul_one,layerL.degree,layerR.degree]
  omega

theorem fork (old : 4 ≤ d) (seed : Seed k a d) :
    (Pays k a d ↔ symbol k (a+2^d) (d+1)=1) ∧
    (Pays k a d ∧ loss (cleared k) a d=2 ∨
      ¬Pays k a d ∧ symbol k (a+2^d) (d+1)=3 ∧ loss (cleared k) a d=0) := by
  have main := read_content old seed
  obtain ⟨l,r⟩ := child_sizes old seed
  have no := no_single_step (localPoly k a d)
  have le : degree2 (onDisk 0 1 (localPoly k a d)) +
      degree2 (onDisk 1 1 (localPoly k a d)) ≤ degree2 (localPoly k a d) := by
    have jump := Stripes.split (segment k (cutoff k d)) a d
    simpa only [localPoly,nesting,mul_zero,add_zero,mul_one] using jump
  have ch := main.degree
  have test := child_test (i:=1) (by decide : 0 < 2) main (by omega)
  rw [Nat.cast_one] at test
  have eq : Pays k a d ↔ symbol k (a+2^d) (d+1)=1 := by
    rw [Pays,← test]
    omega
  have balance := symbol_balance k seed.1
  rw [seed.2.1,seed.2.2] at balance
  unfold size disk at balance
  refine ⟨eq,?_⟩
  unfold loss
  by_cases yes : Pays k a d
  · exact Or.inl ⟨yes,by have := eq.mp yes;omega⟩
  · have := mt eq.mpr yes
    exact Or.inr ⟨yes,by omega,by omega⟩

end Stripes.Seeds

import FillTree
import SplitTree

/- The transfer across many levels changes no public count, at
   any time. The fork proof uses equal prices only on active rows. -/
noncomputable section
namespace BalancedFill
open GapWord FillTree Advance Masks Hidden Pattern Finset
variable {n k t D : ℕ} {w : Rates}

def excess (k t : ℕ) (p : Word) := tally k t p - 1

theorem step (k t : ℕ) {A : Finset Word} (b : Bool)
    (h : (∑ p ∈ A, pay k t p)=0) :
    (∑ p ∈ A.image (List.cons b), excess k t p)=∑ p ∈ A, excess k t p := by
  rw [sum_image (injective b).injOn]
  simp only [excess,tally,sum_sub_distrib,sum_add_distrib,← mul_sum,h,mul_zero,add_zero]

theorem invisible (k t n r f : ℕ) (l : r≤n) :
    ∑ p∈fibre n r f, excess k t p=0 := by
  induction n generalizing r f with
  | zero =>
    apply sum_eq_zero
    intro p m
    have eq := List.length_eq_zero_iff.mp ((member _ _ _ _).mp m).1
    simp [excess,eq,tally]
  | succ n ih =>
    rcases eq_or_lt_of_le l with e|e
    · subst r
      cases f with
      | zero =>
        have v := number (n+1) (n+1) 0 le_rfl
        rw [ways] at v
        rw [card_eq_zero.mp v,sum_empty]
      | succ f =>
        have z : (∑ p ∈ byCount n f, pay k t p)=0 :=
          SplitTree.regroup _ (fun r _ => Advance.zero k t n r f)
        rw [moving,step k t true z]
        exact SplitTree.regroup _ (fun r a => ih r f a)
    have y := Nat.le_of_lt_succ e
    rw [holding n r f y,step k t false (Advance.zero k t n r f),ih r f y]

def tree (k t : ℕ) (w : Rates) : Tree := fun p => tally k t p * weight w p

theorem allowed (a : TwoEnds.present w t (TwoEnds.capacity t)) (p : Word)
    (z : pay k t p≠0) : weight w (false::p)=weight w (true::p) := by
  obtain ⟨_,y,i,r,v⟩ := matched z
  have dt : last p=p.length := (congrArg last v).trans (OneHold.date r)
  simp only [weight,last,List.length_cons,dt]
  rw [Endpoints.snapshot a y (by omega),Endpoints.snapshot a y le_rfl]
  simp [Parking.blend,Settlement.stop,show p.length≠0 by omega]

theorem clocks (a : TwoEnds.present w t (TwoEnds.capacity t)) (k : ℕ) :
    Shows (tree k t w) w := by
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨m,u⟩ := integer k t p
    rw [tree,u]
    exact mul_nonneg (Nat.cast_nonneg _) (paid a.1 _)
  · intro p
    simp only [tree,tally,Tilt.sign,ite_true,Bool.false_eq_true,ite_false]
    rw [cylinder a.1 p]
    by_cases z : pay k t p=0
    · rw [z];ring
    rw [allowed a p z]
    ring
  intro n r f l
  have unit : (∑ p∈fibre n r f, tally k t p)=(ways r f:ℝ) := by
    have z := invisible k t n r f l
    simp only [excess,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,number _ _ _ l] at z
    exact sub_eq_zero.mp z
  calc
    _ = ∑ p ∈ fibre n r f, tally k t p * w n r := by
      refine sum_congr rfl fun p m => ?_
      obtain ⟨len,d,_⟩ := (member _ _ _ _).mp m
      rw [tree,weight,len,d]
    _ = _ := by rw [← sum_mul,unit,cell]

theorem units (k t : ℕ) (a : Units.counted w n D) : counted (tree k t w) n D := by
  obtain ⟨h,m⟩ := canonical_units a
  refine ⟨h,fun p l => ?_⟩
  obtain ⟨u,x⟩ := integer k t p
  obtain ⟨j,y⟩ := m p l
  exact ⟨u*j,by rw [tree,x,mul_left_comm,y,Nat.cast_mul]⟩

theorem fixed (k t : ℕ) (w : Rates) : LockedPasts.fixed k (tree k t w) w :=
  fun p l => by rw [tree,start t p l,one_mul]

end BalancedFill

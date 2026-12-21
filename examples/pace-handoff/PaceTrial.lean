import Pace

/- Direct arithmetic at 17 observed turns. No divisibility or
   primality lemma in this route. The time of the report, the law
   and the size of the population all vary in the minimization. -/
noncomputable section
namespace PaceTrial
open Pace Pattern Flow TwoEnds
variable {t n D : ℕ} {w : Rates}

def first (n t : ℕ) :=
  room n t ∧ visible t ∧ ∀ j, room n j → visible j → t≤j

theorem cost (i j : ℕ) : capacity i≤capacity j ↔ i≤j := by
  rw [capacity,capacity,Nat.add_le_add_iff_right]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

theorem cheapest : optimum n w t D ↔
    first n t ∧ present w t D ∧ D=capacity t := by
  constructor
  · rintro ⟨⟨g,a,b⟩,q⟩
    obtain ⟨v,u⟩ := TwoEnds.sharp t
    have m := (guard a.1 a.2.2.2).mp b
    have eq := le_antisymm (q v t _ ⟨g,u,(guard u.1 u.2.2.2).mpr m⟩) (minimum a)
    refine ⟨⟨g,m,?_⟩,a,eq⟩
    intro j p z
    obtain ⟨r,x⟩ := TwoEnds.sharp j
    exact (cost t j).mp (eq.symm.le.trans (q _ j _ ⟨p,x,(guard x.1 x.2.2.2).mpr z⟩))
  rintro ⟨⟨p,g,y⟩,a,rfl⟩
  refine ⟨⟨p,a,(guard a.1 a.2.2.2).mpr g⟩,?_⟩
  rintro v j E ⟨h,u,b⟩
  exact ((cost _ _).mpr (y j h ((guard u.1 u.2.2.2).mp b))).trans (minimum u)

theorem realize (g : first n t) : ∃ w, optimum n w t (capacity t) := by
  obtain ⟨v,a⟩ := TwoEnds.sharp t
  exact ⟨v,cheapest.mpr ⟨g,a,rfl⟩⟩

theorem no_more (g : optimum n w t D) :
    0<w (t+1) (t+1) ∧ (∀ j, t+1≤j → w (j+1) (j+1)=0) ∧
    (∀ j, t+1≤j → w j 0=1/D) := by
  obtain ⟨z,a,rfl⟩ := cheapest.mp g
  have l := (available.mp z.1).2
  exact ⟨a.2.2.2,fun _ e => Endpoints.no_new a (by omega) e,
    fun _ e => Endpoints.remains a (by omega) e⟩

theorem eighteen : ¬visible 17 := fun h =>
  h 9 1 (by unfold armed; decide) rfl

set_option maxHeartbeats 1500000 in
theorem nineteen : visible 18 := by
  have small : ∀ i j : Fin 19, 0<j.val → j.val<18 →
      j.val*19≠(j.val+1)*i.val := by decide
  intro r f m
  obtain ⟨a,b,c,d⟩ := m
  exact small ⟨r,by omega⟩ ⟨f,by omega⟩ a d

theorem choice : first 16 18 := by
  refine ⟨available.mpr (by decide),nineteen,?_⟩
  intro j h g
  have q : j≠17 := fun e => eighteen (e ▸ g)
  have l := (available.mp h).1
  omega

theorem checked :
    (∃ w, optimum 16 w 18 262145) ∧
    (∀ w t D, optimum 16 w t D → t+1=19 ∧ D=262145 ∧ 0<w 19 19 ∧
      (∀ k, 19≤k → w (k+1) (k+1)=0 ∧ w k 0=1/262145)) := by
  refine ⟨realize choice,?_⟩
  intro v i E p
  obtain ⟨g,_,e⟩ := cheapest.mp p
  have a := g.2.2 18 choice.1 choice.2.1
  have b := choice.2.2 i g.1 g.2.1
  have eq : i=18 := by omega
  subst i E
  obtain ⟨l,r,z⟩ := no_more p
  refine ⟨rfl,rfl,l,fun k j => ⟨r k j,?_⟩⟩
  rw [z k j]
  norm_num [capacity]

end PaceTrial

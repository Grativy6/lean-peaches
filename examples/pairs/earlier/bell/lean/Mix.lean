import Announced
namespace Gaps
open Covers

def joined (P Q : Nat → Prop) (j : Nat) := P j ∨ Q j
/-- Every single book permits a pair needing opposite amounts. -/
def unsplit (n : Nat) (P Q : Nat → Prop) :=
  ∀ i < n, ∃ j k, P j ∧ Q k ∧ sale 0 j i=sale 1 k i

theorem opposite (j i : Nat) : sale 0 j i + sale 1 j i = 1 := by
  rw [formula,formula]
  split <;> omega

theorem overlap (n : Nat) (P Q : Nat → Prop) (L : ∃ j,P j) (H : ∃ k,Q k) :
    unsplit n P Q ↔ Private n 0 (joined P Q) := by
  constructor
  · intro c i t
    obtain ⟨j,k,x,y,e⟩ := c i t
    have := opposite k i
    exact ⟨j,k,Or.inl x,Or.inr y,by omega⟩
  · intro priv i t
    obtain ⟨j,x⟩ := L
    obtain ⟨k,y⟩ := H
    obtain ⟨u,v,r,w,d⟩ := priv i t
    have find : ∃ z, joined P Q z ∧ sale 0 j i ≠ sale 0 z i := by
      by_cases e : sale 0 j i=sale 0 u i
      · exact ⟨v,w,by omega⟩
      · exact ⟨u,r,e⟩
    obtain ⟨z,o,b⟩ := find
    have := opposite z i
    have := opposite k i
    have := opposite j i
    rcases o with p|q
    · by_cases e : sale 0 j i=sale 1 k i
      · exact ⟨j,k,x,y,e⟩
      · exact ⟨z,k,p,y,by omega⟩
    · exact ⟨j,z,x,q,by omega⟩

def isolated (P : Nat → Prop) (j : Nat) :=
  ∀ k, P k → sale 0 k j ≠ sale 1 j j ∨ sale 0 k (j+1) ≠ sale 1 j (j+1)

theorem two_books (P : Nat → Prop) (j : Nat) : isolated P j := by
  intro k _
  have z : sale 1 j j + sale 1 j (j+1) = 2 := by
    rw [formula,formula]
    split <;> split <;> omega
  have a : sale 0 k j + sale 0 k (j+1) ≤ 1 := by
    rw [formula,formula]
    split <;> split <;> omega
  omega
end Gaps

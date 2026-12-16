import DoublePiece

namespace Ladder
open Finset Mixed ExactCut

def doubles (m : ℕ) := (ordered (others m)).image (twice m)
def regular (m : ℕ) := catalogue m 4 ∪ doubles m
def oddTwo (m : ℕ) : Finset (Multiset ℕ) := {↑(relay m),↑(reverseRelay m)}
def roster (m : ℕ) := regular m ∪ oddTwo m

variable {m : ℕ} {xs : List ℕ}

theorem in_double :
    (xs : Multiset ℕ) ∈ doubles m ↔
    ∃ x y, extra m x ∧ extra m y ∧ xs.Perm (eight m x ++ eight m y) := by
  rw [doubles,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    obtain ⟨⟨a,b⟩,_⟩ := sorted_pair.mp h
    exact ⟨x,y,in_others.mp a,in_others.mp b,(Multiset.coe_eq_coe.mp e).symm⟩
  rintro ⟨x,y,a,b,p⟩
  rcases le_total x y with l|l
  · exact ⟨(x,y),sorted_pair.mpr ⟨⟨in_others.mpr a,in_others.mpr b⟩,l⟩,Multiset.coe_eq_coe.mpr p.symm⟩
  exact ⟨(y,x),sorted_pair.mpr ⟨⟨in_others.mpr b,in_others.mpr a⟩,l⟩,
    Multiset.coe_eq_coe.mpr (p.trans List.perm_append_comm).symm⟩

theorem in_regular : (xs : Multiset ℕ) ∈ regular m ↔
    ∃ i j k ys, (∀ x ∈ ys, extra m x) ∧ i+j+k+2*ys.length = 4 ∧
      xs.Perm (pieces m i j k ys) := by
  rw [regular,mem_union,in_catalogue (by decide),in_double]
  constructor
  · rintro ((⟨i,j,k,h,p⟩|⟨i,j,k,x,h,e,p⟩)|⟨x,y,h,g,p⟩)
    · exact ⟨i,j,k,[],by simp,by simpa using h,by simpa [pieces,blocks] using p⟩
    · exact ⟨i,j,k,[x],by simp [h],e,by simpa [pieces,blocks] using p⟩
    exact ⟨0,0,0,[x,y],by simp [h,g],rfl,by simpa [pieces,blocks,clean,times] using p⟩
  rintro ⟨i,j,k,zs,h,e,p⟩
  match zs with
  | [] =>
    exact Or.inl (Or.inl ⟨i,j,k,by simpa using e,by simpa [pieces,blocks] using p⟩)
  | [x] =>
    exact Or.inl (Or.inr ⟨i,j,k,x,h _ (by simp),e,by simpa [pieces,blocks] using p⟩)
  | x::y::zs =>
    simp only [List.length_cons] at e
    have z : zs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [show i=0 by omega,show j=0 by omega,show k=0 by omega,z] at p
    exact Or.inr ⟨x,y,h _ (by simp),h _ (by simp),by simpa [pieces,blocks,clean,times] using p⟩

theorem in_twins : (xs : Multiset ℕ) ∈ oddTwo m ↔
    xs.Perm (relay m) ∨ xs.Perm (reverseRelay m) := by
  simp [oddTwo,Multiset.coe_eq_coe]

theorem in_roster : (xs : Multiset ℕ) ∈ roster m ↔ assembled m 4 xs := by
  rw [roster,mem_union,in_regular,in_twins]
  constructor
  · rintro (⟨i,j,k,ys,h,e,p⟩|p|p)
    · exact ⟨0,0,i,j,k,ys,h,by omega,by simpa [twins,times] using p⟩
    · exact ⟨1,0,0,0,0,[],by simp,rfl,by simpa [twins,times,pieces,clean,blocks] using p⟩
    exact ⟨0,1,0,0,0,[],by simp,rfl,by simpa [twins,times,pieces,clean,blocks] using p⟩
  rintro ⟨p,q,i,j,k,ys,h,e,t⟩
  by_cases z : p+q = 0
  · left
    exact ⟨i,j,k,ys,h,by omega,by simpa [twins,times,show p = 0 by omega,show q = 0 by omega] using t⟩
  right
  have y : ys = [] := List.length_eq_zero_iff.mp (by omega)
  rw [show i=0 by omega,show j=0 by omega,show k=0 by omega,y] at t
  rcases (by omega : (p=1 ∧ q=0) ∨ (p=0 ∧ q=1)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (by simpa [twins,times,pieces,clean,blocks] using t)
  exact Or.inr (by simpa [twins,times,pieces,clean,blocks] using t)
end Ladder

import Crossings
namespace Repair

def double (s : Stock) (i : Nat) := s i false=true ∧ s i true=true
def box (n : Nat) (s : Stock) := ∃ i j, i<j ∧ j<n ∧ double s i ∧ double s j
def trio (n : Nat) (s : Stock) :=
  ∃ a b c u, a<b ∧ b<c ∧ c<n ∧ s a u=true ∧ s b (!u)=true ∧ s c u=true

variable {n a b c : Nat} {s : Stock}
theorem use_double (d : double s a) (x : Bool) : s a x=true := by
  cases x
  · exact d.1
  · exact d.2
theorem box_ok (p : box n s) : bothWays n s := by
  obtain ⟨a,b,l,r,A,B⟩ := p
  intro i h x
  by_cases t : i<b
  · exact ⟨b,r,Or.inl ⟨t,use_double B x⟩⟩
  · exact ⟨a,by omega,Or.inr ⟨by omega,use_double A (!x)⟩⟩

theorem trio_ok (p : trio n s) : bothWays n s := by
  obtain ⟨a,b,c,u,i1,i2,m,A,B,C⟩ := p
  intro i h x
  by_cases e : x=u
  · subst x
    by_cases z : i<c
    · exact ⟨c,m,Or.inl ⟨z,C⟩⟩
    · exact ⟨b,by omega,Or.inr ⟨by omega,B⟩⟩
  · have v : x=(!u) := by cases x <;> cases u <;> simp_all
    subst x
    by_cases z : i<b
    · exact ⟨b,by omega,Or.inl ⟨z,B⟩⟩
    · exact ⟨a,by omega,Or.inr ⟨by omega,by simpa using A⟩⟩

theorem first_double (h : bothWays n s) (z : a<n)
    (first : ∀ j<n, ∀ x, s j x=true → a≤j) (d : double s a) : trio n s ∨ box n s := by
  have later (x : Bool) : ∃ j<n, a<j ∧ s j x=true := by
    obtain ⟨j,m,⟨e,y⟩|⟨e,y⟩⟩ := h a z x
    · exact ⟨j,m,e,y⟩
    · have := first j m _ y;omega
  obtain ⟨b,v,f,B⟩ := later true
  obtain ⟨c,w,g,C⟩ := later false
  rcases Nat.lt_trichotomy b c with l|e|r
  · exact Or.inl ⟨a,b,c,false,f,l,w,d.1,B,C⟩
  · subst c; exact Or.inr ⟨a,b,f,v,d,C,B⟩
  · exact Or.inl ⟨a,c,b,true,g,r,v,d.2,C,B⟩

theorem first_single (h : bothWays n s) (z : a<n)
    (first : ∀ j<n, ∀ x, s j x=true → a≤j)
    {u : Bool} (A : s a u=true) (no : s a (!u) ≠ true) : trio n s := by
  obtain ⟨b,v,y⟩ := h a z (!u)
  have earlier (j : Nat) (m : j<n) (w : s j (!u)=true) : a<j := by
    have := first j m _ w
    by_cases e : j=a
    · exact (no (e ▸ w)).elim
    omega
  have finish (i : Nat) (m : i<n) (B : s i (!u)=true) : trio n s := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨j,w,⟨l,C⟩|⟨l,C⟩⟩ := h i m u
      · exact ⟨a,i,j,u,earlier _ m B,l,w,A,B,C⟩
      · exact ih j l w C
  rcases y with ⟨_,B⟩|⟨l,B⟩
  · exact finish b v B
  · have := first b v _ B;omega

theorem complete_iff (N : 0<n) :
    full n true s ↔ trio n s ∨ box n s := by
  rw [full_iff]
  refine ⟨?_,fun v => v.elim trio_ok box_ok⟩
  intro h
  have least (b : Nat) (m : b<n) (x : Bool) (saw : s b x=true) :
      ∃ a<n, (∀ j<n, ∀ t, s j t=true → a≤j) ∧ ∃ u, s a u=true := by
    induction b using Nat.strongRecOn generalizing x with
    | ind b ih =>
      by_cases e : ∃ j<b, ∃ t, s j t=true
      · obtain ⟨j,l,t,y⟩ := e
        exact ih _ l (by omega) t y
      · exact ⟨b,m,fun j _ t y => Nat.le_of_not_gt (fun l => e ⟨j,l,t,y⟩),x,saw⟩
  obtain ⟨i,w,l⟩ := h 0 N false
  obtain ⟨a,z,f,u,A⟩ := least i w false (l.elim And.right fun bad => by omega)
  by_cases both : s a (!u)=true
  · apply first_double h z f
    cases u <;> exact ⟨by assumption,by assumption⟩
  · exact Or.inl (first_single h z f A both)
end Repair

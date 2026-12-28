import HeldRecords
namespace Source17
open TwoReadings

def budget (g : Graph) (m : Bool) (a b : Nat) (r : Result) (n : Nat) :=
  ∃ us : List Nat,us.length≤n ∧ forces g m a b us r
def least (g : Graph) (m : Bool) (a b : Nat) (r : Result) (k : Nat) :=
  ∀ n,budget g m a b r n ↔ k≤n
def short (g : Graph) (a b n : Nat) :=
  ∃ z l r,Path g a z l ∧ Path g b z r ∧ l.length+r.length≤n
def roster (g : Graph) (a b : Nat) (vs : List Nat) :=
  vs.Nodup ∧ ∀ x,x∈vs ↔ reaches g a x ∨ reaches g b x

variable {g : Graph} {m : Bool} {a b x n : Nat} {us vs l r : List Nat}

-- Trim both paths before counting the records. They can meet earlier
-- than the particular name that first caught the reader's attention.
theorem trim (p : Path g a x l) (q : Path g b x r) (left : l.Nodup) (right : r.Nodup) :
    ∃ z u v, Path g a z u ∧ Path g b z v ∧ (u++v).Nodup ∧ u⊆l ∧ v⊆r := by
  induction p with
  | here y => exact ⟨y,[],r,.here _,q,right,by simp,fun _ h => h⟩
  | @hop y s z xs e _ ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp left
    by_cases h : y∈r
    · obtain ⟨u,v,eq,t,_⟩ := split q h
      rw [eq] at right
      exact ⟨y,[],u,.here _,t,(List.nodup_append.mp right).1,by simp,
        fun _ j => eq.symm ▸ List.mem_append_left v j⟩
    obtain ⟨w,u,v,l1,r1,disj,s1,s2⟩ := ih q nd
    have miss : y∉u++v := by
      intro mem
      rcases List.mem_append.mp mem with j|j
      · exact fresh (s1 j)
      · exact h (s2 j)
    exact ⟨w,y::u,v,.hop e l1,r1,List.nodup_cons.mpr ⟨miss,disj⟩,
      List.cons_subset_cons _ s1,s2⟩

theorem shrink (p : supplied g a b us) : short g a b us.length := by
  obtain ⟨_,_,_,l1,r1,a1,b1⟩ := p
  obtain ⟨_,l2,t,h⟩ := simple l1
  obtain ⟨_,r2,s,k⟩ := simple r1
  obtain ⟨z,u,v,l3,r3,nd,left,right⟩ := trim l2 r2 t s
  have small : u++v⊆us := by
    intro i mem
    rcases List.mem_append.mp mem with w|w
    · exact a1 (h (left w))
    · exact b1 (k (right w))
  have hi := nd.length_le_of_subset small
  rw [List.length_append] at hi
  exact ⟨z,u,v,l3,r3,hi⟩

theorem cheap : budget g m a b .no n ↔ m=false ∨ short g a b n := by
  constructor
  · rintro ⟨us,lo,t⟩
    rcases no.mp t with e|h
    · exact Or.inl e
    obtain ⟨z,u,v,p,q,up⟩ := shrink h
    exact Or.inr ⟨z,u,v,p,q,Nat.le_trans up lo⟩
  · rintro (e|⟨z,u,v,p,q,up⟩)
    · exact ⟨[],Nat.zero_le _,no.mpr (Or.inl e)⟩
    exact ⟨u++v,by rwa [List.length_append],no.mpr (Or.inr
      ⟨z,u,v,p,q,fun _ j => List.mem_append_left _ j,fun _ j => List.mem_append_right _ j⟩)⟩

theorem full_price {answer : Result} (actual : tells g m a b answer) (other : answer≠.no)
    (all : roster g a b vs) : least g m a b answer vs.length := by
  have need (xs) (h : forces g m a b xs answer) : full g a b xs := by
    cases answer with
    | yes => exact (yes.mp h).2
    | unresolved => exact (undecided.mp h).2
    | no => exact (other rfl).elim
  intro n
  constructor
  · rintro ⟨xs,len,p⟩
    have save : vs⊆xs := by
      intro y mem
      rcases (all.2 y).mp mem with v|v
      · exact (need xs p).1 y v
      · exact (need xs p).2 y v
    exact Nat.le_trans (all.1.length_le_of_subset save) len
  · intro fit
    exact ⟨vs,fit,locked ⟨fun y v => (all.2 y).mpr (Or.inl v),
      fun y v => (all.2 y).mpr (Or.inr v)⟩ actual⟩

theorem split_answers (g : Graph) (a b : Nat) : least g false a b .no 0 :=
  fun _ => ⟨fun _ => Nat.zero_le _,fun _ => cheap.mpr (Or.inl rfl)⟩

theorem adjacent (p : short g a b 1) :
    a=b ∨ b∈parents (g a) ∨ a∈parents (g b) := by
  obtain ⟨z,l,r,h,k,c⟩ := p
  cases h with
  | here =>
    cases k with
    | here => exact Or.inl rfl
    | hop e q =>
      rw [List.length_cons] at c
      cases q with
      | here => exact Or.inr (Or.inr e)
      | hop => simp at c
  | hop e q =>
    rw [List.length_cons] at c
    have small := List.eq_nil_of_length_eq_zero (show r.length=0 by omega)
    subst r
    cases k
    cases q with
    | here => exact Or.inr (Or.inl e)
    | hop => simp at c

end Source17

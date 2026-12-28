import Sheet
namespace Logbook
open Sections

def switches (h : Label) : Setting := fun i => decide (h i<h (i+1))
def firstBound (n : Nat) (r : Report) (w : Setting) :=
  fits r w ∧ ∀ i, i≤n → ∃ p q, Route (graph n r) 0 i p q ∧ before w i+q=p
def lastBound (n : Nat) (r : Report) (w : Setting) :=
  fits r w ∧ ∀ i, i≤n → ∃ p q, Route (graph n r) i 0 p q ∧ before w i+p=q
def certificate (n : Nat) (r : Report) (a b : Setting) :=
  lastBound n r a ∧ firstBound n r b

variable {n i : Nat} {r : Report} {h : Label} {a b w : Setting}

theorem real (s : respects (graph n r) h) (hi : i≤n) :
    h 0+before (switches h) i=h i := by
  induction i with
  | zero => simp [before]
  | succ i ih =>
    obtain ⟨go,back⟩ := inLinks hi
    have up := s _ _ _ _ (List.mem_append.mpr (Or.inl go))
    have low := s _ _ _ _ (List.mem_append.mpr (Or.inl back))
    rw [before]
    have := ih (by omega)
    simp only [num,switches,decide_eq_true_eq]
    split <;> omega

theorem model (ok : located n r) (s : respects (graph n r) h) :
    fits r (switches h) := by
  apply (precise ok _).mpr
  intro i j p q edge
  obtain ⟨u,v⟩ := safeGraph ok _ _ _ _ edge
  have := real s u
  have := real s v
  have := s _ _ _ _ edge
  omega

-- A shortest bound from zero forces the earliest possible crossings.
theorem first (ok : located n r) (z : optimal n (graph n r) h) :
    firstBound n r (switches h) := by
  obtain ⟨root,law,cost⟩ := z
  refine ⟨model ok law,?_⟩
  intro i hi
  obtain ⟨p,q,path,eq⟩ := cost i hi
  have := real law hi
  exact ⟨p,q,path,by omega⟩

-- On the reversed graph, subtract all distances from the offset n.
-- The free return along neighboring cuts keeps this difference natural.
theorem last (ok : located n r) (z : optimal n (rev (graph n r)) h) :
    lastBound n r (switches (fun j => n-h j)) := by
  obtain ⟨root,law,cost⟩ := z
  have bound : ∀ i, i≤n → h i≤n := by
    intro i hi
    have := debit law (reverseRoute (backward r hi))
    omega
  let v := fun j => n-h j
  have fit : respects (graph n r) v := by
    intro x y p q e
    obtain ⟨i,j⟩ := safeGraph ok _ _ _ _ e
    have := bound _ i;have := bound _ j
    have := law _ _ _ _ ((flip _ _ _ _ _).mpr e)
    unfold v;omega
  refine ⟨model ok fit,?_⟩
  intro i hi
  obtain ⟨p,q,path,eq⟩ := cost i hi
  have value := real fit hi
  have := bound i hi
  refine ⟨p,q,returnRoute path,?_⟩
  change before (switches v) i+p=q
  have root' : v 0=0 := by unfold v;omega
  have end' : v i=n-h i := rfl
  omega

theorem inspect (ok : located n r) :
    impossible (graph n r) ∨ ∃ a b, certificate n r a b := by
  rcases bothSearches ok with bad|⟨x,y,l,u⟩
  · exact Or.inl bad
  · exact Or.inr ⟨_,_,last ok u,first ok l⟩

theorem pinned (ok : located n r) (proof : certificate n r a b)
    (seen : fits r w) (hi : i≤n) :
    before a i≤before w i ∧ before w i≤before b i := by
  have valid := (precise ok w).mp seen
  obtain ⟨p,q,down,lo⟩ := proof.1.2 i hi
  obtain ⟨u,v,up,high⟩ := proof.2.2 i hi
  have := debit valid down
  have := debit valid up
  have root : before w 0=0 := rfl
  omega

theorem inconsistent (ok : located n r) :
    impossible (graph n r) ↔ ¬∃ w, fits r w := by
  constructor
  · rintro bad ⟨w,h⟩;exact rejects ((precise ok _).mp h) bad
  · intro no
    rcases inspect ok with bad|⟨a,b,proof⟩
    · exact bad
    · exact False.elim (no ⟨a,proof.1.1⟩)
end Logbook

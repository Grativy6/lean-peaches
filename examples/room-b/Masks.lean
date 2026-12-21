import GapWord

/- Explicit finite fibres of the hold/change word. This lets us
   compare a canonical assignment with arbitrary hidden assignments
   under the very same observable table. -/
namespace Masks
open Finset GapWord Pattern

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

def byCount (n f : ℕ) := (words n).filter (fun p => changes p=f)
def fibre (n r f : ℕ) := (words n).filter (fun p => last p=r ∧ changes p=f)

theorem membership (p : Word) (n : ℕ) : p ∈ words n ↔ p.length=n := by
  induction n generalizing p with
  | zero => simp [words,List.length_eq_zero_iff]
  | succ n ih =>
    rw [words]
    cases p with
    | nil => simp
    | cons a p => cases a <;> simp [ih]

theorem by_count (p : Word) (n f : ℕ) :
    p ∈ byCount n f ↔ p.length=n ∧ changes p=f := by simp [byCount,membership]

theorem member (p : Word) (n r f : ℕ) :
    p ∈ fibre n r f ↔ p.length=n ∧ last p=r ∧ changes p=f := by simp [fibre,membership]

theorem injective (b : Bool) : Function.Injective (List.cons b : Word → Word) :=
  fun _ _ h => (List.cons.inj h).2

theorem empty_count (p : Word) :
    changes p=0 ↔ p=List.replicate p.length false := by
  induction p with
  | nil => simp [changes]
  | cons a p ih =>
    cases a <;> simp [changes,List.replicate_succ,ih]

theorem zero (n : ℕ) : byCount n 0={List.replicate n false} := by
  ext p
  rw [by_count,mem_singleton,empty_count]
  constructor
  · rintro ⟨e,h⟩
    rwa [← e]
  rintro rfl
  simp

theorem split (n f : ℕ) :
    byCount (n+1) (f+1) =
    (byCount n (f+1)).image (List.cons false) ∪ (byCount n f).image (List.cons true) := by
  ext p
  cases p with
  | nil => simp [by_count]
  | cons b p => cases b <;> simp [by_count,changes]

theorem total_count (n f : ℕ) : #(byCount n f)=n.choose f := by
  induction n generalizing f with
  | zero =>
    cases f with
    | zero => simp [zero]
    | succ f =>
      have h : byCount 0 (f+1)=∅ := by simp [byCount,words,changes]
      simp [h]
  | succ n ih =>
    cases f with
    | zero => simp [zero]
    | succ f =>
      have dis : Disjoint ((byCount n (f+1)).image (List.cons false))
          ((byCount n f).image (List.cons true)) := by
        rw [disjoint_left]
        intro p l r
        obtain ⟨u,_,rfl⟩ := mem_image.mp l
        simp at r
      rw [split,card_union_of_disjoint dis,card_image_of_injective _ (injective _),
        card_image_of_injective _ (injective _),ih,ih,Nat.choose_succ_succ,Nat.add_comm]

theorem holding (n r f : ℕ) (l : r≤n) :
    fibre (n+1) r f = (fibre n r f).image (List.cons false) := by
  ext p
  cases p with
  | nil => simp [member]
  | cons b p =>
    cases b
    · simp [member,last,changes]
    simp only [member,List.length_cons,Nat.succ.injEq,last,mem_image,List.cons.injEq]
    simp
    omega

theorem moving (n f : ℕ) :
    fibre (n+1) (n+1) (f+1) = (byCount n f).image (List.cons true) := by
  ext p
  cases p with
  | nil => simp [member]
  | cons b p =>
    have l := in_range p
    cases b
    · simp [member,last]
      omega
    simp [member,last,changes,by_count]

theorem number (n r f : ℕ) (l : r≤n) : #(fibre n r f)=ways r f := by
  induction n generalizing r with
  | zero =>
    rw [show r=0 by omega]
    cases f <;> simp [fibre,words,last,changes,ways,Finset.filter_singleton]
  | succ n ih =>
    rcases eq_or_lt_of_le l with e|lt
    · subst r
      cases f with
      | zero =>
        have e : fibre (n+1) (n+1) 0=∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro p m
          obtain ⟨s,a,b⟩ := (member _ _ _ _).mp m
          cases p with
          | nil => simp at s
          | cons c p =>
            have h := in_range p
            cases c <;> simp [last,changes] at a b s; omega
        rw [e,card_empty,ways]
      | succ f =>
        rw [moving,card_image_of_injective _ (injective _),total_count,ways]
    have a := Nat.le_of_lt_succ lt
    rw [holding n r f a,card_image_of_injective _ (injective _),ih r a]

end Masks

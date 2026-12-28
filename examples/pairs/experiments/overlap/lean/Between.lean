import Bounds
namespace Logbook
open Sections

-- A minimum of shifted feasible labels still meets all local bounds.
def blend (a b : Setting) (i j k : Nat) : Label := fun t =>
  min (before b t+before a j) (before a t+before b i+k)
def realize (a b : Setting) (i j k : Nat) := switches (blend a b i j k)
def can (r : Report) (i j k : Nat) := ∃ w, fits r w ∧ tally i j w=k
def total (n : Nat) (r : Report) (k : Nat) := ∃ w, fits r w ∧ before w n=k

variable {n i j k : Nat} {r : Report} {a b : Setting}

theorem closed (ok : located n r) (left : fits r a) (right : fits r b) (i j k : Nat) :
    respects (graph n r) (blend a b i j k) := by
  intro x y p q edge
  have lo := (precise ok a).mp left _ _ _ _ edge
  have hi := (precise ok b).mp right _ _ _ _ edge
  unfold blend;omega

theorem pack (ok : located n r) (ij : i≤j) (endAt : j≤n) (left : fits r a) (right : fits r b)
    (lo : tally i j a≤k) (hi : k≤tally i j b) :
    fits r (realize a b i j k) ∧ tally i j (realize a b i j k)=k := by
  have law := closed ok left right i j k
  refine ⟨model ok law,?_⟩
  have atI := real law (Nat.le_trans ij endAt)
  have atJ := real law endAt
  simp only [tally,Nat.min_eq_left ij,Nat.max_eq_right ij,realize] at lo hi ⊢
  have u := (span a i j ij).1
  have v := (span b i j ij).1
  unfold blend at atI atJ ⊢;omega

theorem interval (ok : located n r) (ij : i≤j) (endAt : j≤n)
    {x y : Nat} (l : can r i j x) (u : can r i j y) (lo : x≤k) (hi : k≤y) :
    can r i j k := by
  obtain ⟨a,left,rfl⟩ := l
  obtain ⟨b,right,rfl⟩ := u
  exact ⟨_,pack ok ij endAt left right lo hi⟩

theorem spectrum (ok : located n r) (proof : certificate n r a b)
    (i : Nat) (hi : i≤n) (k : Nat) :
    total i r k ↔ before a i≤k ∧ k≤before b i := by
  constructor
  · rintro ⟨w,v,rfl⟩;exact pinned ok proof v hi
  · rintro ⟨l,u⟩
    have origin : ∀ w, tally 0 i w=before w i := by intro w;simp [tally,before]
    obtain ⟨s,eq⟩ := pack ok (Nat.zero_le i) hi proof.1.1 proof.2.1
      (show tally 0 i a≤k by rw [origin];exact l)
      (show k≤tally 0 i b by rw [origin];exact u)
    rw [origin] at eq;exact ⟨_,s,eq⟩

-- Two actual settings and just two path receipts are enough if only
-- the final total matters. No all-pairs distance table is needed.
def capTicket (n : Nat) (r : Report) (a b : Setting) :=
  fits r a ∧ fits r b ∧
  (∃ p q, Route (graph n r) n 0 p q ∧ before a n+p=q) ∧
  (∃ p q, Route (graph n r) 0 n p q ∧ before b n+q=p)

theorem reduce (proof : certificate n r a b) : capTicket n r a b :=
  ⟨proof.1.1,proof.2.1,proof.1.2 _ (Nat.le_refl _),proof.2.2 _ (Nat.le_refl _)⟩

theorem finalRange (ok : located n r) (ticket : capTicket n r a b) (k : Nat) :
    total n r k ↔ before a n≤k ∧ k≤before b n := by
  obtain ⟨left,right,⟨p,q,down,x⟩,u,v,up,y⟩ := ticket
  constructor
  · rintro ⟨w,m,rfl⟩
    have valid := (precise ok w).mp m
    have l := debit valid down;have t := debit valid up
    have : before w 0=0 := rfl
    omega
  · rintro ⟨l,h⟩
    have origin : ∀ w, tally 0 n w=before w n := by intro w;simp [tally,before]
    obtain ⟨s,eq⟩ := pack ok (Nat.zero_le n) (Nat.le_refl n) left right
      (show tally 0 n a≤k by rw [origin];exact l)
      (show k≤tally 0 n b by rw [origin];exact h)
    rw [origin] at eq;exact ⟨_,s,eq⟩
end Logbook

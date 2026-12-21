import Arrival

/- Which observations can be obtained from which? All results in this
   file concern Print.device, the writer with a prescribed block per turn. -/
namespace Reading
open Blocks Arrival
variable {k n : Nat}

def post (B C : Layout k n) :=
  ∃ f : Nat → Nat, ∀ t, t≤n → ∀ a, f (B.site t a)=C.site t a

theorem same_word (hk : 2≤k) (B C : Layout k n) :
    post B C ↔ ∃ f : Nat → Nat, ∀ a h, List.length h=n →
      f (Print.emit B (a::h))=Print.emit C (a::h) := by
  constructor
  · rintro ⟨f,p⟩
    refine ⟨f,?_⟩
    intro a h l
    rw [value,value]
    exact p _ (Nat.le_trans (index a h) (Nat.le_of_eq l)) _
  · rintro ⟨f,p⟩
    refine ⟨f,?_⟩
    intro t l a
    obtain ⟨z,e⟩ := test_pair hk a l
    have h := p a _ z
    rwa [value,value,e] at h

theorem carries {B C : Layout k n}
    (joins : ∀ t, t<n → B.edge t=C.edge t) {i j} (m : i≤n) (l : j≤n)
    {a b} (e : B.site i a=B.site j b) : C.site i a=C.site j b := by
  have eq := distinct B m l e
  subst b
  by_cases v : i≤j
  · exact (Arrival.compare C a v l).mpr
      (fun t p q => (joins t (by omega)).symm.trans ((Arrival.compare B a v l).mp e t p q))
  have u : j≤i := by omega
  exact ((Arrival.compare C a u m).mpr
    (fun t p q => (joins t (by omega)).symm.trans
      ((Arrival.compare B a u m).mp e.symm t p q))).symm

/-- Postprocessing is possible exactly for identical orders.
    Equal counts, even equal counts for every label, do not suffice. -/
theorem post_iff (B C : Layout k n) :
    post B C ↔ ∀ t, t<n → B.edge t=C.edge t := by
  constructor
  · rintro ⟨f,h⟩ t l
    have q := congrArg f (B.contact t l)
    rw [h _ (by omega),h _ (by omega)] at q
    exact ((neighbor _ _ l).mp q.symm).symm
  · intro joins
    classical
    let P := fun z y => ∃ t, t≤n ∧ ∃ a, B.site t a=z ∧ C.site t a=y
    let f := fun z => if h : ∃ y, P z y then Classical.choose h else 0
    refine ⟨f,?_⟩
    intro t l a
    have h : ∃ y, P (B.site t a) y := ⟨_,t,l,a,rfl,rfl⟩
    obtain ⟨i,m,b,e,u⟩ := Classical.choose_spec h
    exact (dite_eq_left h).trans (u.symm.trans (carries joins m l e))

def combined (B C : Layout k n) :=
  ∃ f : Nat → Nat → Nat, ∀ t, t≤n → ∀ a, f (B.site t a) (C.site t a) = t

theorem clock (hk : 2≤k) (B C : Layout k n) :
    combined B C ↔ ∃ f : Nat → Nat → Nat, ∀ a h, List.length h=n →
      f (Print.emit B (a::h)) (Print.emit C (a::h)) = since a h := by
  constructor
  · rintro ⟨f,p⟩
    refine ⟨f,?_⟩
    intro a h l
    rw [value,value]
    exact p _ (Nat.le_trans (index a h) (Nat.le_of_eq l)) _
  · rintro ⟨f,p⟩
    refine ⟨f,?_⟩
    intro t l a
    obtain ⟨z,e⟩ := test_pair hk a l
    have h := p a _ z
    rwa [value,value,e] at h

theorem disjoint {B C : Layout k n} (e : ∀ t, t<n → B.edge t ≠ C.edge t)
    {i j} (m : i≤n) (l : j≤n) {a b}
    (x : B.site i a = B.site j b) (y : C.site i a = C.site j b) : i=j := by
  have g := distinct B m l x
  subst b
  by_cases h : i<j
  · have v := (Arrival.compare B a (Nat.le_of_lt h) l).mp x i (Nat.le_refl _) h
    have u := (Arrival.compare C a (Nat.le_of_lt h) l).mp y i (Nat.le_refl _) h
    exact (e i (by omega) (v.trans u.symm)).elim
  by_cases r : j<i
  · have v := (Arrival.compare B a (Nat.le_of_lt r) m).mp x.symm j (Nat.le_refl _) r
    have u := (Arrival.compare C a (Nat.le_of_lt r) m).mp y.symm j (Nat.le_refl _) r
    exact (e j (by omega) (v.trans u.symm)).elim
  omega

theorem joint_iff (B C : Layout k n) :
    combined B C ↔ ∀ t, t<n → B.edge t ≠ C.edge t := by
  constructor
  · rintro ⟨f,h⟩ t l e
    have p := h (t+1) (by omega) (B.edge t)
    rw [B.contact t l,e,C.contact t l,h _ (by omega)] at p
    omega
  · intro e
    classical
    let P := fun x y t => t≤n ∧ ∃ a, B.site t a=x ∧ C.site t a=y
    let f := fun x y => if h : ∃ i, P x y i then Classical.choose h else 0
    refine ⟨f,?_⟩
    intro t l a
    have h : ∃ i, P (B.site t a) (C.site t a) i := ⟨t,l,a,rfl,rfl⟩
    obtain ⟨m,b,x,y⟩ := Classical.choose_spec h
    exact (dite_eq_left h).trans (disjoint e m l x y)

/-- Any single record misses a change time as soon as there is a join. -/
theorem alone (B : Layout k n) (p : 0<n) : ¬ combined B B := by
  intro h
  exact (joint_iff B B).mp h 0 p rfl

end Reading

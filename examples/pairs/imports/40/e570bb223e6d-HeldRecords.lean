import Footprints

namespace Source17
open TwoReadings

def agrees (g h : Graph) (us : List Nat) := ∀ x∈us, g x=h x
def forces (g : Graph) (m : Bool) (a b : Nat) (us : List Nat) (r : Result) :=
  ∀ h, agrees g h us → tells h m a b r

def supplied (g : Graph) (a b : Nat) (us : List Nat) :=
  ∃ z l r, Path g a z l ∧ Path g b z r ∧ l⊆us ∧ r⊆us

def full (g : Graph) (a b : Nat) (us : List Nat) := covers g a us ∧ covers g b us
def fill (g : Graph) (us : List Nat) (e : Entry) : Graph := fun i => if i∈us then g i else e

variable {g h : Graph} {s x y a b : Nat} {us l : List Nat} {m : Bool} {r : Result}

theorem present (g : Graph) (us : List Nat) (e : Entry) : agrees g (fill g us e) us :=
  fun _ mem => by simp [fill,mem]

theorem actual (p : forces g m a b us r) : tells g m a b r :=
  p g (fun _ _ => rfl)

theorem carry (eq : agrees g h us) (p : Path g x y l) (sub : l⊆us) : Path h x y l := by
  induction p with
  | here => exact .here _
  | @hop a b _ _ e _ ih =>
    rw [eq a (sub List.mem_cons_self)] at e
    exact .hop e (ih fun _ u => sub (List.mem_cons_of_mem _ u))

theorem behind (p : Path (fill g us .gap) x y l) : Path g x y l ∧ l⊆us := by
  induction p with
  | here => exact ⟨.here _,by simp⟩
  | @hop a b _ _ e _ ih =>
    have known : a∈us := by
      by_cases inU : a∈us
      · exact inU
      simp [fill,inU,parents] at e
    rw [←present g us .gap a known] at e
    refine ⟨.hop e ih.1,?_⟩
    intro z t
    rcases List.mem_cons.mp t with rfl|u
    · exact known
    · exact ih.2 u

theorem no : forces g m a b us .no ↔ m=false ∨ supplied g a b us := by
  constructor
  · intro p
    have ans := p _ (present g us .gap)
    rcases ans with e|⟨z,⟨l,t⟩,r,q⟩
    · exact Or.inl e
    exact Or.inr ⟨z,l,r,(behind t).1,(behind q).1,(behind t).2,(behind q).2⟩
  · rintro (e|⟨z,l,r,t,q,i,j⟩) h agree
    · exact Or.inl e
    exact Or.inr ⟨z,⟨l,carry agree t i⟩,⟨r,carry agree q j⟩⟩

theorem step (r : reaches g s x) (e : y∈parents (g x)) : reaches g s y := by
  obtain ⟨_,p⟩ := r
  exact ⟨_,append p (.hop e (.here _))⟩

-- The next edge is known on the side that already has a full record.
theorem reflect_path (eq : agrees g h us) (covered : covers g s us)
    (p : Path h x y l) (inG : reaches g s x) : Path g x y l := by
  induction p with
  | here => exact .here _
  | @hop a _ _ _ e _ ih =>
    rw [←eq a (covered a inG)] at e
    exact .hop e (ih (step inG e))

theorem unchanged (eq : agrees g h us) (covered : covers g s us) :
    Path g s y l ↔ Path h s y l :=
  ⟨fun p => carry eq p (fun _ u => covered _ (footprint p u)),
   fun p => reflect_path eq covered p ⟨_,.here _⟩⟩

theorem still (eq : agrees g h us) (covered : covers g s us) : covers h s us := by
  rintro z ⟨_,p⟩
  exact covered z ⟨_,(unchanged eq covered).mpr p⟩

theorem stable (eq : agrees g h us) (covered : covers g s us) :
    closed g s ↔ closed h s := by
  constructor
  · rintro ⟨k,v⟩
    refine ⟨k,fun y l p => ?_⟩
    have q := (unchanged eq covered).mpr p
    rw [←eq y (covered _ ⟨_,q⟩)]
    exact v _ _ q
  · rintro ⟨k,v⟩
    refine ⟨k,fun y l p => ?_⟩
    rw [eq y (covered _ ⟨_,p⟩)]
    exact v _ _ ((unchanged eq covered).mp p)

theorem locked (all : full g a b us) (answer : tells g m a b r) : forces g m a b us r := by
  intro h eq
  have same : meeting g a b ↔ meeting h a b := by
    unfold meeting reaches
    simp only [unchanged eq all.1,unchanged eq all.2]
  have ua := stable eq all.1
  have ub := stable eq all.2
  cases r <;> simp only [tells,←same,←ua,←ub] <;> exact answer

theorem must_cover (disjoint : ∀ h, agrees g h us → ¬meeting h a b) : full g a b us := by
  let h := fill g us (.via a [b])
  have diff := disjoint h (present _ _ _)
  have ca : covers h a us := by
    intro z p
    by_cases mem : z∈us
    · exact mem
    exact (diff ⟨b,step p (by simp [h,fill,mem,parents]),⟨_,.here _⟩⟩).elim
  have cb : covers h b us := by
    intro z p
    by_cases mem : z∈us
    · exact mem
    exact (diff ⟨a,⟨_,.here _⟩,step p (by simp [h,fill,mem,parents])⟩).elim
  have eq : agrees h g us := fun x mem => (present g us _ x mem).symm
  exact ⟨still eq ca,still eq cb⟩

theorem yes : forces g m a b us .yes ↔ tells g m a b .yes ∧ full g a b us :=
  ⟨fun p => ⟨actual p,must_cover fun h e => (p h e).2.1⟩,fun p => locked p.2 p.1⟩

theorem undecided : forces g m a b us .unresolved ↔ tells g m a b .unresolved ∧ full g a b us :=
  ⟨fun p => ⟨actual p,must_cover fun h e => (p h e).2.1⟩,fun p => locked p.2 p.1⟩

end Source17

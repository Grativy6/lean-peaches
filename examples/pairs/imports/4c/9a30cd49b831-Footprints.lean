import Source17

namespace Source17
open TwoReadings

def seen (g : Graph) : Nat → Nat → List Nat
  | 0,x => [x]
  | n+1,x => x :: (parents (g x)).flatMap (seen g n)
def done (g : Graph) : Nat → Nat → Bool
  | 0,_ => false
  | n+1,x => known (g x) && (parents (g x)).all (done g n)
def trail (g : Graph) (n x : Nat) : Trail := ⟨seen g n x,done g n x⟩

def tells (g : Graph) (m : Bool) (a b : Nat) : Result → Prop
  | .yes => m=true ∧ ¬meeting g a b ∧ closed g a ∧ closed g b
  | .no => m=false ∨ meeting g a b
  | .unresolved => m=true ∧ ¬meeting g a b ∧ ¬(closed g a ∧ closed g b)

def solve (g : Graph) (m : Bool) (a b : Nat) (vs : List Nat) :=
  second m (overlap (trail g (vs.length+1) a) (trail g (vs.length+1) b))

variable {g : Graph} {x y z n a b : Nat} {vs : List Nat}

theorem visited : y∈seen g n x ↔ ∃ l,Path g x y l ∧ l.length≤n := by
  induction n generalizing x with
  | zero =>
    simp only [seen,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[],.here _,by decide⟩
    · rintro ⟨l,p,h⟩
      have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
      subst l
      cases p
      rfl
  | succ n ih =>
    rw [seen,List.mem_cons,List.mem_flatMap]
    constructor
    · rintro (rfl|⟨z,e,h⟩)
      · exact ⟨[],.here _,Nat.zero_le _⟩
      obtain ⟨l,p,k⟩ := ih.mp h
      exact ⟨_,.hop e p,Nat.succ_le_succ k⟩
    · rintro ⟨l,p,h⟩
      cases p with
      | here => exact Or.inl rfl
      | hop e q =>
        rw [List.length_cons] at h
        exact Or.inr ⟨_,e,ih.mpr ⟨_,q,Nat.le_of_succ_le_succ h⟩⟩

theorem finished : done g n x=true ↔ bounded g x n := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact (Nat.not_lt_zero _ (h x [] (.here x)).1).elim
  | succ n ih =>
    rw [done,Bool.and_eq_true_iff,List.all_eq_true]
    constructor
    · rintro ⟨k,children⟩ y l p
      cases p with
      | here => exact ⟨Nat.zero_lt_succ _,k⟩
      | hop e q =>
        obtain ⟨s,h⟩ := (ih.mp (children _ e)) _ _ q
        exact ⟨Nat.succ_lt_succ s,h⟩
    · intro h
      refine ⟨(h _ _ (.here x)).2,fun z e => ih.mpr ?_⟩
      intro y l p
      obtain ⟨s,w⟩ := h _ _ (.hop e p)
      exact ⟨Nat.lt_of_succ_lt_succ s,w⟩

theorem reaches_all (v : covers g x vs) : y∈seen g (vs.length+1) x ↔ reaches g x y := by
  rw [visited]
  constructor
  · rintro ⟨_,p,_⟩;exact ⟨_,p⟩
  · rintro ⟨_,p⟩
    obtain ⟨l,q,nd,_⟩ := simple p
    have size := nd.length_le_of_subset (show l⊆vs from fun _ t => v _ (footprint q t))
    exact ⟨l,q,by omega⟩

theorem closes_all (v : covers g x vs) : done g (vs.length+1) x=true ↔ closed g x :=
  ⟨fun h => ⟨_,finished.mp h⟩,fun h => finished.mpr (cap vs v h)⟩

theorem meet_iff (ha : covers g a vs) (hb : covers g b vs) :
    (seen g (vs.length+1) a).any (fun i => (seen g (vs.length+1) b).contains i) = true
      ↔ meeting g a b := by
  simp only [List.any_eq_true,List.contains_iff_mem,reaches_all ha,reaches_all hb,meeting]

theorem correct (ha : covers g a vs) (hb : covers g b vs) (m : Bool) (r : Result) :
    solve g m a b vs = r ↔ tells g m a b r := by
  have meet := meet_iff ha hb
  have both : (done g (vs.length+1) a && done g (vs.length+1) b)=true ↔ closed g a ∧ closed g b :=
    Bool.and_eq_true_iff.trans (and_congr (closes_all ha) (closes_all hb))
  unfold solve overlap
  by_cases same : ((trail g (vs.length+1) a).seen.any (fun i =>
      (trail g (vs.length+1) b).seen.contains i))=true
  · rw [ite_eq_left same]
    have h := meet.mp same
    cases r <;> cases m <;> simp [tells,h,second]
  rw [ite_eq_right same]
  have h : ¬meeting g a b := fun p => same (meet.mpr p)
  by_cases ready : ((trail g (vs.length+1) a).closed && (trail g (vs.length+1) b).closed)=true
  · rw [ite_eq_left ready]
    have d := both.mp ready
    cases r <;> cases m <;> simp [tells,h,d.1,d.2,second]
  rw [ite_eq_right ready]
  have d : ¬(closed g a ∧ closed g b) := fun p => ready (both.mpr p)
  cases r <;> cases m <;> simp [tells,h,d,second]

end Source17

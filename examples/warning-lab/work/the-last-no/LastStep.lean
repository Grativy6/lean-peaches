import EarnedShelf

namespace LastStep
open EarnedShelf.Learning

variable {B S : Type} {meaning : B → S} {v w : B → Prop}

/-- There are exactly two possible meanings. Each may be carried by many books. -/
def Two (meaning : B → S) (v : B → Prop) : Prop :=
  ∃ x y, v x ∧ v y ∧ meaning x ≠ meaning y ∧
    ∀ z, v z → meaning z = meaning x ∨ meaning z = meaning y

/-- Quantify over all nonempty subsets of this record. -/
def FirstIsLast (meaning : B → S) (v : B → Prop) : Prop :=
  ¬Settled meaning v ∧ ∀ w, Refines w v → Open w →
    (LearnsAbout meaning v w ↔ Settled meaning w)

theorem disagree (live : Open v) (notYet : ¬Settled meaning v) :
    ∃ x y, v x ∧ v y ∧ meaning x ≠ meaning y := by
  obtain ⟨x,h⟩ := live
  apply Classical.byContradiction
  intro no
  apply notYet
  exact ⟨meaning x,⟨x,h⟩,fun y hy => Classical.byContradiction fun ne =>
    no ⟨x,y,h,hy,Ne.symm ne⟩⟩

theorem learn_when_settled (notYet : ¬Settled meaning v)
    (done : Settled meaning w) : LearnsAbout meaning v w := by
  obtain ⟨a,h⟩ := done
  exact ⟨fun z => z=a,h,fun before => notYet ⟨a,before⟩⟩

theorem Two.start (pair : Two meaning v) : ¬Settled meaning v := by
  obtain ⟨x,y,a,b,ne,_⟩ := pair
  rintro ⟨_,h⟩
  exact ne ((h.2 x a).trans (h.2 y b).symm)

theorem Two.last (pair : Two meaning v) : FirstIsLast meaning v := by
  refine ⟨pair.start,fun w step live => ⟨?_,learn_when_settled pair.start⟩⟩
  intro learn
  obtain ⟨x,y,_,_,_,only⟩ := pair
  obtain ⟨t,⟨r,rh,er⟩,lost⟩ := (learns_about_iff meaning step live).mp learn
  have keep (z) (h : w z) : meaning z≠t := fun e => lost ⟨z,h,e⟩
  rcases only r rh with eq|eq
  · exact ⟨meaning y,live,fun z h => (only z (step z h)).resolve_left
      (fun e => keep z h (e.trans (eq.symm.trans er)))⟩
  · exact ⟨meaning x,live,fun z h => (only z (step z h)).resolve_right
      (fun e => keep z h (e.trans (eq.symm.trans er)))⟩

theorem first_is_last_iff (live : Open v) :
    FirstIsLast meaning v ↔ Two meaning v := by
  refine ⟨?_,Two.last⟩
  intro law
  obtain ⟨x,y,hx,hy,apart⟩ := disagree live law.1
  let without := fun z => v z ∧ meaning z≠meaning x
  have step : Refines without v := fun _ h => h.1
  have left : without y := ⟨hy,Ne.symm apart⟩
  have ok : Open without := ⟨y,left⟩
  have learned := (learns_about_iff meaning step ok).mpr
    ⟨meaning x,⟨x,hx,rfl⟩,fun ⟨_,mem,eq⟩ => mem.2 eq⟩
  obtain ⟨_,one⟩ := (law.2 without step ok).mp learned
  refine ⟨x,y,hx,hy,apart,fun z hz => ?_⟩
  by_cases h : meaning z=meaning x
  · exact Or.inl h
  · exact Or.inr ((one.2 z ⟨hz,h⟩).trans (one.2 y left).symm)

-- A question earns an answer on each of its live outcomes.
def Decides (meaning : B → S) (v : B → Prop) {A : Type} (ask : B → A) : Prop :=
  ∀ a, Open (fun x => v x ∧ ask x=a) → Settled meaning (fun x => v x ∧ ask x=a)

theorem decides_iff {A : Type} (ask : B → A) : Decides meaning v ask ↔
    ∀ x y, v x → v y → ask x=ask y → meaning x=meaning y := by
  constructor
  · intro decide x y hx hy eq
    obtain ⟨_,one⟩ := decide (ask y) ⟨y,hy,rfl⟩
    exact (one.2 x ⟨hx,eq⟩).trans (one.2 y ⟨hy,rfl⟩).symm
  · intro one a live
    obtain ⟨x,hx,g⟩ := live
    exact ⟨meaning x,⟨x,hx,g⟩,fun y hy => one y x hy.1 hx (hy.2.trans g.symm)⟩

theorem other_bit {a b c : Bool} (x : a≠c) (y : b≠c) : a=b := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

/-- With only two answers available, a decisive binary question has
    no spare distinction for private differences within either answer. -/
theorem no_spare_bit (pair : Two meaning v) (ask : B → Bool) :
    Decides meaning v ask ↔
      ∀ x y, v x → v y → (ask x=ask y ↔ meaning x=meaning y) := by
  rw [decides_iff]
  refine ⟨?_,fun both x y a b => (both x y a b).mp⟩
  intro earn x y a b
  refine ⟨earn x y a b,?_⟩
  intro same
  obtain ⟨l,r,hl,hr,ne,only⟩ := pair
  have rival : ∃ z, v z ∧ meaning x ≠ meaning z := by
    rcases only x a with e|e
    · exact ⟨r,hr,fun h => ne (e.symm.trans h)⟩
    · exact ⟨l,hl,fun h => ne (h.symm.trans e)⟩
  obtain ⟨z,hz,g⟩ := rival
  exact other_bit (fun eq => g (earn x z a hz eq))
    (fun eq => g (same.trans (earn y z b hz eq)))

theorem one_bit_exists (pair : Two meaning v) :
    ∃ ask : B → Bool, Decides meaning v ask := by
  classical
  obtain ⟨x,y,_,_,_,only⟩ := pair
  refine ⟨fun z => decide (meaning z=meaning x), (decides_iff _).mpr ?_⟩
  intro u w hu hw eq
  have same : meaning u=meaning x ↔ meaning w=meaning x := by
    simpa only [decide_eq_decide] using eq
  by_cases a : meaning u=meaning x
  · exact a.trans (same.mp a).symm
  · exact ((only u hu).resolve_left a).trans ((only w hw).resolve_left (mt same.mpr a)).symm

end LastStep

import LastStep
import TinyNo

namespace LastStep
open EarnedShelf.Learning TinyNo.Evidence

variable {B S T : Type} {v cut : B → Prop} {f : B → S} {g : B → T}

/-- Chat's two definitions coincide, with survival built into each. -/
theorem same_event (v cut : B → Prop) (f : B → S) :
    Meaningful v cut f ↔ LearnsAbout f v (After v cut) := by
  have shrink : Refines (After v cut) v := fun _ h => h.1
  constructor
  · rintro ⟨live,lost⟩
    exact (learns_about_iff f shrink live).mpr lost
  · intro learn
    have live : Open (After v cut) := by
      obtain ⟨_,proof,_⟩ := learn
      exact proof.1
    exact ⟨live,(learns_about_iff f shrink live).mp learn⟩

/-- Retained detail can merge meanings, but it cannot divide an old one. -/
def Coarser (v : B → Prop) (f : B → S) (g : B → T) :=
  ∀ x y, v x → v y → f x=f y → g x=g y

theorem intact_or_silent (step : Coarser v f g) (tiny : Minimal v cut f) :
    Minimal v cut g ↔ LearnsAbout g v (After v cut) := by
  rw [←same_event]
  refine ⟨fun a => a.1,?_⟩
  obtain ⟨_,s,_,fine⟩ := (minimal_iff _ _ _).mp tiny
  rintro ⟨alive,t,w⟩
  obtain ⟨old,all⟩ := (last_support _ _ _ _).mp w
  obtain ⟨r,hr,atR⟩ := old
  have gone := all r hr atR
  have key := (fine r hr).mp gone
  apply (minimal_iff _ _ _).mpr
  refine ⟨alive,t,⟨r,hr,atR⟩,fun x hx => ⟨?_,all x hx⟩⟩
  intro h
  exact (step x r hx hr (((fine x hx).mp h).trans key.symm)).trans atR

theorem minimal_finishes (tiny : Minimal v cut f) :
    Settled f (After v cut) ↔ Two f v := by
  obtain ⟨live,s,⟨x,hx,e⟩,all⟩ := (minimal_iff _ _ _).mp tiny
  obtain ⟨y,hy,no⟩ := live
  have keep : After v cut y := ⟨hy,no⟩
  constructor
  · rintro ⟨t,h⟩
    refine ⟨x,y,hx,hy,?_,fun z hz => ?_⟩
    · exact fun he => no ((all y hy).mpr (he.symm.trans e))
    · by_cases off : cut z
      · exact Or.inl (((all z hz).mp off).trans e.symm)
      · exact Or.inr ((h.2 z ⟨hz,off⟩).trans (h.2 y keep).symm)
  · intro pair
    have learn := (same_event _ _ _).mp tiny.1
    exact (pair.last.2 _ (fun _ h => h.1) ⟨y,keep⟩).mp learn

/-- When it vanishes, a live rival outside the cut has exactly the
    coarse answer carried by the removed witness. -/
theorem silence_iff (step : Coarser v f g) (tiny : Minimal v cut f)
    {x : B} (live : v x) (out : cut x) :
    ¬ LearnsAbout g v (After v cut) ↔ ∃ y, After v cut y ∧ g y=g x := by
  constructor
  · intro quiet
    apply Classical.byContradiction
    intro absent
    exact quiet ((same_event _ _ _).mp ⟨tiny.1.1,g x,⟨x,live,rfl⟩,absent⟩)
  · rintro ⟨y,h,eq⟩ learn
    obtain ⟨_,t,_,all⟩ := (minimal_iff _ _ _).mp ((intact_or_silent step tiny).mpr learn)
    exact h.2 ((all y h.1).mpr (eq.trans ((all x live).mp out)))

open TinyNo.Choice

-- A winning action changes even though neither possible plan disappears.
theorem pause (k : Nat) :
    LearnsAbout id prior (After prior dropOne) ∧
    ¬LearnsAbout supportsA prior (After prior dropOne) ∧
    ¬Settled supportsA (After prior dropOne) ∧
    side k false false < side k false true ∧ side k true true < side k true false := by
  have old : Two supportsA prior :=
    ⟨.remaining,.alternative,trivial,trivial,by decide,fun z _ => by cases z <;> simp [supportsA]⟩
  have small := (same_event _ _ _).mp fine_only.1.1
  have quiet := mt (same_event _ _ _).mpr fine_only.2
  exact ⟨small,quiet,fun s => quiet (learn_when_settled old.start s),
    (tiny_strict_change k).2⟩

/-- If the speaker also rejects the hint, the remaining reading is
    alone. The first correction did not supply this second one. -/
theorem second_correction :
    let w := After prior dropOne
    let noHint := fun s : Story => s = .remaining
    Minimal w noHint supportsA ∧ Settled supportsA (After w noHint) := by
  intro w noHint
  have rest : After w noHint .alternative :=
    ⟨⟨trivial,by unfold dropOne;decide⟩,by unfold noHint;decide⟩
  have still : w .remaining := ⟨trivial,by unfold dropOne;decide⟩
  constructor
  · apply (minimal_iff _ _ _).mpr
    refine ⟨⟨_,rest⟩,true,⟨_,still,rfl⟩,?_⟩
    intro h hh
    cases h with
    | withdrawn => exact (hh.2 rfl).elim
    | remaining => exact iff_of_true rfl rfl
    | alternative => exact iff_of_false (by unfold noHint;decide) (by decide)
  · refine ⟨false,⟨_,rest⟩,?_⟩
    intro s h
    cases s with
    | withdrawn => exact (h.1.2 rfl).elim
    | remaining => exact (h.2 rfl).elim
    | alternative => rfl

end LastStep

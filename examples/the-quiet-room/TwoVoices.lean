import EarnTwo
import TheQuietRoom

/-!
# Two voices

Here a "site" is a possible answer to the fear question. We count
different answers represented in the room, not the number of people.
Keep the reading "exactly two people" separate. We give a test for
exactly two people afraid at the end of the file.
-/
namespace TwoVoices
open BeforeOne EarnTwo QuietRoom

/-- Every represented answer needs a witness. -/
def Voices {P : Type} (fear : P → Prop) : World Bool
  | false => ∃ i, ¬ fear i
  | true => ∃ i, fear i

theorem two_bool (w : World Bool) : Two w ↔ w false ∧ w true := by
  constructor
  · rintro ⟨x,y,hx,hy,diff,_⟩
    cases x <;> cases y
    · exact (diff rfl).elim
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
    · exact (diff rfl).elim
  · rintro ⟨a,b⟩
    exact ⟨false,true,a,b,by decide,fun z _ => by cases z <;> simp⟩

theorem voices_iff {P : Type} (F : P → Prop) :
    Two (Voices F) ↔ Mixed F := by
  rw [two_bool]
  exact and_comm

/-- An actual split has two distinct witnesses even without decidable
equality on the people. -/
theorem two_people {P : Type} {F : P → Prop} (both : Two (Voices F)) :
    ∃ i j, F i ∧ ¬ F j ∧ i ≠ j := by
  obtain ⟨⟨i,yes⟩,j,no⟩ := (voices_iff _).mp both
  exact ⟨i,j,yes,no,fun eq => no (eq ▸ yes)⟩

/-- A change in just one person's speech can certify suppression in
the matched model. It cannot certify the existence of a fear-free person. -/
theorem quiet_never_forces_two {P : Type} (W : P → Prop) :
    ¬ CountTwo (fun w => ∃ F, Quiet W F ∧ w = Voices F) := by
  intro h
  have full := h.2 _ ⟨_, all_fits W, rfl⟩
  obtain ⟨i,hi⟩ := ((voices_iff _).mp full).2
  exact hi trivial

/-- Both rooms are completely silent in public. Precisely the same
person speaks under protection. One room has both states and the other
has just one. This is a pair of distinct hidden explanations. -/
theorem same_return :
    let W := fun i : Bool => i = true
    let full := fun _ : Bool => True
    Quiet W W ∧ Quiet W full ∧ Two (Voices W) ∧
      One (Voices full) ∧ Two (pair W full) := by
  intro W full
  refine ⟨least_fits W,all_fits W,(voices_iff W).mpr ?_,?_,pair_two ?_⟩
  · exact ⟨⟨true,rfl⟩,false,by decide⟩
  · refine ⟨true,⟨true,trivial⟩,?_⟩
    intro b hb
    cases b
    · obtain ⟨_,nf⟩ := hb
      exact (nf trivial).elim
    · rfl
  · intro eq
    have h : W false := by rw [eq]; trivial
    exact Bool.noConfusion h

/-- Two possible statuses derived from the true count and population. -/
def Kinds (n k : Nat) : World Bool
  | false => k < n
  | true  => 0 < k

def Rooms (y s u e : Nat) : Family Bool :=
  fun w => ∃ k, Tally.Fits y s u e k ∧ w = Kinds (y+s+u) k

/-- A tally earns exactly two kinds of answer iff both counts outlast
the error budget. Passing is allowed, even by a majority. -/
theorem earn_both (y s u e : Nat) :
    CountTwo (Rooms y s u e) ↔ e < y ∧ e < s := by
  rw [← Tally.mixed_forced]
  constructor
  · intro h k fit
    exact ((two_bool _).mp (h.2 _ ⟨k,fit,rfl⟩)).symm
  · intro h
    refine ⟨⟨_,y,Tally.live y s u e,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (two_bool _).mpr (h k hk).symm

/-- A different question. When is the number afraid itself forced to
equal two? A pass or even one possible error prevents this exact count. -/
theorem exactly_two_afraid (y s u e : Nat) :
    (∀ k, Tally.Fits y s u e k → k = 2) ↔ y = 2 ∧ u = 0 ∧ e = 0 := by
  constructor
  · intro h
    have true_count := h _ (Tally.live y s u e)
    have bottom := h (y-e) ((Tally.range_iff _ _ _ _ _).mpr (by omega))
    have top := h (y+s+u-(s-e)) ((Tally.range_iff _ _ _ _ _).mpr (by omega))
    omega
  · intro h k fit
    rw [Tally.range_iff] at fit
    omega

/-- Two of each answer, two passes, one possible error. -/
theorem six_chairs :
    CountTwo (Rooms 2 2 2 1) ∧
      (∀ k, Tally.Fits 2 2 2 1 k ↔ 1 ≤ k ∧ k ≤ 5) :=
  ⟨(earn_both _ _ _ _).mpr (by decide),fun k => Tally.range_iff 2 2 2 1 k⟩

/-- On the two possible answers the very same criterion earns one cut
in every compatible room. Each side has a witness, with identities unknown. -/
theorem one_cut_tally (y s u e : Nat) :
    (∀ k, Tally.Fits y s u e k → One (Cuts (Kinds (y+s+u) k))) ↔
      e < y ∧ e < s := by
  simp only [← two_iff_one_cut, two_bool, Kinds]
  rw [← Tally.mixed_forced]
  exact ⟨fun h k f => (h k f).symm, fun h k f => (h k f).symm⟩

end TwoVoices

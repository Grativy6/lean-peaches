import ControlPath
import LastRival
import TinyAndLast

namespace Window.PrimeBand
open EarnedShelf.Learning LastStep TinyNo.Evidence

-- Each stage refines a set of natural rows. Keep the meaning fixed at
-- the last base-17 digit even as the observed pair grows more precise.
def record (d : ℕ) (n : ℕ) := Seen (17^d) 72761 n
def digit (n : ℕ) := n%17

theorem step_record (d : ℕ) : Refines (record (d+1)) (record d) :=
  fun _ h => Seen.lower h (Nat.pow_dvd_pow 17 (Nat.le_succ d))

theorem stamp (d n : ℕ) :
    record d n ↔ (n%17^d)∈aloud 17 72761 d := by
  rw [exact_list (by decide),and_iff_right (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<17)))]
  exact ⟨fun h => same_seen h (Nat.mod_modEq _ _),
    fun h => same_seen h (Nat.mod_modEq _ _).symm⟩

theorem stage1 (n : ℕ) : record 1 n ↔ n%17=1 ∨ n%17=9 := by
  rw [stamp,depth_control.1,pow_one]
  simp

theorem stage2 (n : ℕ) : record 2 n ↔ n%289=52 ∨ n%289=43 := by
  rw [stamp,depth_control.2.1,show 17^2=289 by decide]
  simp

theorem stage3 (n : ℕ) : record 3 n ↔ n%4913=43 := by
  rw [stamp,depth_control.2.2.1,show 17^3=4913 by decide,List.mem_singleton]

theorem nodoor : ¬ Open (record 4) := by
  rintro ⟨n,h⟩
  rw [stamp,end_control] at h
  contradiction

theorem no_vacuous (fact : ℕ → Prop) : ¬Knows (record 4) fact :=
  fun h => nodoor h.1

theorem still_two : Two digit (record 2) := by
  refine ⟨52,43,(stage2 _).mpr (by decide),(stage2 _).mpr (by decide),
    by decide,fun z h => ?_⟩
  exact (stage1 z).mp (step_record _ z h)

theorem progress_without_resolution :
    Learns (record 1) (record 2) ∧ ¬LearnsAbout digit (record 1) (record 2) := by
  have first := step_record 1
  have ok : Open (record 2) := ⟨43,(stage2 _).mpr (by decide)⟩
  constructor
  · exact (learns_iff_excludes first ok).mpr
      ⟨1,(stage1 _).mpr (by decide),mt (stage2 1).mp (by decide)⟩
  · intro gain
    obtain ⟨q,⟨r,h,e⟩,lost⟩ := (learns_about_iff digit first ok).mp gain
    subst q
    rcases (stage1 r).mp h with a|a
    · exact lost ⟨52,(stage2 _).mpr (by decide),a.symm⟩
    · exact lost ⟨43,(stage2 _).mpr (by decide),a.symm⟩

theorem resolved_at_three :
    LearnsAbout digit (record 2) (record 3) ∧ Knows (record 3) (fun n => digit n=9) := by
  have ok : Open (record 3) := ⟨43,(stage3 _).mpr (by decide)⟩
  have fact : Knows (record 3) (fun n => digit n=9) := by
    refine ⟨ok,?_⟩
    intro n h
    have rel := (stage3 n).mp h
    unfold digit
    rw [←Nat.mod_mod_of_dvd n (by decide : 17∣4913),rel]
  exact ⟨(still_two.last.2 _ (step_record 2) ok).mpr ⟨9,fact⟩,fact⟩

def rejectOne (n : ℕ) := digit n=1
def fullUpdate (n : ℕ) := ¬record 3 n

theorem earned_no :
    Minimal (record 2) rejectOne digit ∧ Settled digit (After (record 2) rejectOne) := by
  have exact : Minimal (record 2) rejectOne digit := by
    apply (minimal_iff _ _ _).mpr
    exact ⟨⟨43,(stage2 _).mpr (by decide),by unfold rejectOne digit;decide⟩,1,
      ⟨52,(stage2 _).mpr (by decide),rfl⟩,fun _ _ => Iff.rfl⟩
  exact ⟨exact,(minimal_finishes exact).mpr still_two⟩

theorem spent_more :
    Meaningful (record 2) fullUpdate digit ∧ ¬Minimal (record 2) fullUpdate digit := by
  have after : After (record 2) fullUpdate=record 3 := by
    funext n
    exact propext ⟨fun h => Classical.byContradiction h.2,
      fun h => ⟨step_record 2 _ h,fun no => no h⟩⟩
  constructor
  · rw [same_event,after]
    exact resolved_at_three.1
  · intro m
    have small : Within (record 2) rejectOne fullUpdate := by
      intro n _ one yes
      have := resolved_at_three.2.2 n yes
      unfold rejectOne at one
      omega
    have waste : fullUpdate 332 := mt (stage3 _).mp (by decide)
    have lost := m.2 rejectOne earned_no.1.1 small 332 ((stage2 _).mpr (by decide)) waste
    exact (by unfold rejectOne digit;decide : ¬rejectOne 332) lost

theorem one_row_is_not_one_label :
    ¬Meaningful (record 2) (fun n => n=52) digit := by
  rintro ⟨_,t,⟨n,hn,e⟩,gone⟩
  by_cases h : n=52
  · subst n
    exact gone ⟨341,⟨(stage2 _).mpr (by decide),by decide⟩,e⟩
  exact gone ⟨n,⟨hn,h⟩,e⟩

end Window.PrimeBand

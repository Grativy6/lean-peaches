import Verdict
import Hall

/-! A worked receipt. Seven passes, one failure, applause. -/
namespace Peaches.Encore
open Hearing Verdict Live

variable {n a b : Nat} {s : Log n}

/-- With a favorable vote and no control, retaining all four profiles
    is equivalent to a live split on the bench. -/
theorem all_four_iff :
    (∀ skill effect : Bool, ∃ w x, Fits a b s w ∧ x.pitch = true ∧
      (Able w ↔ skill = true) ∧ Won x = effect) ↔
      (Total s.no ≤ a ∧ ∃ i, s.yes i ≤ b) := by
  rw [← two_worlds]
  constructor
  · intro h
    obtain ⟨u, _, hu, _, full, _⟩ := h true true
    obtain ⟨v, _, hv, _, weakTable, _⟩ := h false true
    exact ⟨⟨u,hu,full.mpr rfl⟩, ⟨v,hv,fun hv' => Bool.noConfusion (weakTable.mp hv')⟩⟩
  · exact four_profiles

/-- Precisely when a single further trial can settle a genuinely open job verdict. -/
theorem last_trial (live : Both a b s) :
    Can a b s 1 ↔ Total s.no = a ∧ debt b s = 1 := by
  rw [cost_iff, imp_iff_right live, remaining]
  obtain ⟨x,y⟩ := live_iff.mp live
  omega

def seven : Log 4 :=
  ⟨fun i => if i = 3 then 1 else 2, fun i => if i = 3 then 1 else 0⟩

theorem split_seven : Both 1 1 seven :=
  two_worlds.mpr ⟨by decide, 3, by decide⟩

theorem nine_only_if_right (i : Fin 4) :
    (Can 1 1 (pass seven i) 0 ∧ Can 1 1 (miss seven i) 0) ↔ i = 3 := by
  have eq : remaining 1 1 seven - 1 = 0 := by decide
  have good := optimal_first split_seven i
  rw [eq] at good
  rw [good]
  by_cases e : i = 3 <;> simp [seven,e]

theorem ninth_pass :
    Coherent 1 1 (pass seven 3) ∧ ∀ w, Fits 1 1 (pass seven 3) w → Able w := by
  have real : Coherent 1 1 (pass seven 3) := ⟨_,fits_all.mpr (by decide)⟩
  refine ⟨real, (forced_yes real).mpr ?_⟩
  unfold Covered
  decide

theorem ninth_miss :
    Coherent 1 1 (miss seven 3) ∧ ∀ w, Fits 1 1 (miss seven 3) w → ¬ Able w := by
  apply forced_no.mpr
  exact ⟨⟨exceptOne 3, by unfold Fits; decide⟩, by decide⟩

/-- The ninth try resolves only the work axis. -/
theorem applause_still_open (log : Log n) :
    ¬ KnowBoth a b log ⟨none, some true⟩ := by
  rw [both_iff]
  simp [SettlesVote]

/-- Once the work verdict is earned, a silent counterpart to the yes suffices. -/
theorem one_more_bit (real : Coherent a b s) (settled : ¬ Both a b s) (control : Bool) :
    KnowBoth a b s ⟨some control, some true⟩ := by
  refine (both_iff _).mpr ⟨real, ?_, by cases control <;> simp [SettlesVote]⟩
  by_cases over : a < Total s.no
  · exact Or.inl over
  refine Or.inr fun i => Nat.lt_of_not_ge fun low => ?_
  exact settled (two_worlds.mpr ⟨Nat.le_of_not_gt over,i,low⟩)

end Peaches.Encore

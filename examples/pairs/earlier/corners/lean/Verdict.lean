import Hearing
import Fixed

/-! A fitted work table and a fitted audience may be paired arbitrarily.
    This is a substantive scope choice. It forbids using charm as a proxy
    for work or the converse. -/
namespace Peaches.Verdict
open Hearing
variable {n a b : Nat} {s : Log n}

def Coherent (a b : Nat) (s : Log n) := ∃ w, Fits a b s w
def Covered (b : Nat) (s : Log n) := ∀ i, b < s.yes i

theorem forced_yes (real : Coherent a b s) :
    (∀ w, Fits a b s w → Able w) ↔ Covered b s := by
  constructor
  · intro all i
    obtain ⟨w, fit⟩ := real
    have enough := able_possible.mp ⟨w,fit,all w fit⟩
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨other, lacks⟩ := rival enough small
    exact lacks (all _ other)
  · intro cover w fit i
    apply Decidable.byContradiction
    intro weak
    have h := Nat.le_trans (le_total _ i) fit.2
    simp only [weak] at h
    exact Nat.not_le.mpr (cover i) h

theorem forced_no :
    (Coherent a b s ∧ ∀ w, Fits a b s w → ¬ Able w) ↔
    Coherent a b s ∧ a < Total s.no := by
  refine and_congr_right fun _ => ?_
  rw [← Nat.not_le, ← able_possible]
  exact ⟨fun h ⟨w,fit,ok⟩ => h _ fit ok, fun h w fit ok => h ⟨w,fit,ok⟩⟩

/-- No amount of work elsewhere recovers a missing test on this model. -/
theorem open_job (i : Fin n) (light : s.yes i ≤ b) (few : Total s.no ≤ a) :
    Fits a b s (fun _ => true) ∧ Fits a b s (exceptOne i) ∧ ¬ Able (exceptOne i) :=
  ⟨fits_all.mpr few, rival few light⟩

theorem unbounded_rehearsal (i : Fin n) (few : Total s.no ≤ a) :
    ∃ b, Live.Both a b s :=
  ⟨s.yes i, two_worlds.mpr ⟨few,i,Nat.le_refl _⟩⟩

def KnowBoth (a b : Nat) (s : Log n) (r : Ballots) : Prop :=
  Coherent a b s ∧ ∀ u v x y, Fits a b s u → Fits a b s v →
    Accepts r x → Accepts r y → ((Able u ↔ Able v) ∧ Won x = Won y)

/-- Exact answer for partial work records and partial control information.
    Neither room can settle a live split in the other room. -/
theorem both_iff (r : Ballots) :
    KnowBoth a b s r ↔ Coherent a b s ∧
      (a < Total s.no ∨ Covered b s) ∧ SettlesVote r := by
  constructor
  · rintro ⟨real,h⟩
    obtain ⟨z, hz⟩ := vote_live r
    refine ⟨real, ?_, (vote_iff r).mp ?_⟩
    · by_cases many : a < Total s.no
      · exact Or.inl many
      · have full := (fits_all (b := b)).mpr (Nat.le_of_not_gt many)
        exact Or.inr ((forced_yes real).mp (fun w fit =>
          (h _ _ _ _ full fit hz hz).1.mp (fun _ => rfl)))
    · obtain ⟨u,hu⟩ := real
      exact fun x y hx hy => (h _ _ x y hu hu hx hy).2
  · rintro ⟨real,work,voice⟩
    refine ⟨real, fun u v x y hu hv hx hy => ⟨?_, (vote_iff r).mpr voice x y hx hy⟩⟩
    rcases work with many | cover
    · have no := (forced_no.mpr ⟨real,many⟩).2
      exact iff_of_false (no u hu) (no v hv)
    · have yes := (forced_yes real).mpr cover
      exact iff_of_true (yes u hu) (yes v hv)

/-- Keep the speech, the favorable vote and the entire audit log unchanged.
The four profiles are obtained by independently varying one job and one vote. -/
theorem four_profiles (split : Live.Both a b s) :
    ∀ skill effect : Bool, ∃ w x, Fits a b s w ∧ x.pitch = true ∧
      (Able w ↔ skill = true) ∧ Won x = effect := by
  intro skill effect
  have work : ∃ w, Fits a b s w ∧ (Able w ↔ skill = true) := by
    cases skill with
    | true =>
      obtain ⟨w,hw,good⟩ := split.1
      exact ⟨w,hw,iff_of_true good rfl⟩
    | false =>
      obtain ⟨w,hw,weak⟩ := split.2
      exact ⟨w,hw,iff_of_false weak (by decide)⟩
  obtain ⟨w,fit,ok⟩ := work
  exact ⟨w,⟨!effect,true⟩,fit,rfl,ok, by cases effect <;> rfl⟩

theorem four_jobs :
    (∀ k, (∃ p : Fin 4 → Nat, Fixed.Separates 1 1 p ∧ Total p ≤ k) ↔ 12 ≤ k) ∧
    (∀ k, Live.Can 1 1 (Live.empty 4) k ↔ 9 ≤ k) :=
  ⟨fun _ => Fixed.budget_iff, fun _ => Live.start_iff (by decide)⟩

end Peaches.Verdict

import PaceMass
import PaceMeaning
import HiddenMinimum
import Quantifiers

/- Match the two-clock instrument to the robust ring contract,
   then separate it from a maker's ability to choose hidden weights. -/
noncomputable section
namespace PaceBridge
open GapWord Hidden Pattern Pace PaceMass Actual HiddenPolicy PaceTrial TwoEnds
variable {n t D : ℕ} {w : Rates}

theorem same_job (p : 0<n) : Pace.accepts n w t D ↔ robust n w t D := by
  rw [Pace.accepts,available,Quantifiers.guarantee]
  constructor
  · rintro ⟨⟨l,u⟩,a,g⟩
    exact ⟨a,l,(PaceMeaning.criterion (by omega)).mp ((guard a.1 a.2.2.2).mp g)⟩
  rintro ⟨a,l,q⟩
  exact ⟨⟨l,by omega⟩,a,(guard a.1 a.2.2.2).mpr
    ((PaceMeaning.criterion (by omega)).mpr q)⟩

theorem same_optimum (p : 0<n) :
    optimum n w t D ↔ ClosingRule.optimum n w t D := by
  have u (v i E) : Pace.accepts n v i E ↔ ClosingRule.candidate n v i E :=
    (same_job p).trans robust_iff
  constructor
  · exact fun h => ⟨(u _ _ _).mp h.1,fun v i E f => h.2 v i E ((u _ _ _).mpr f)⟩
  exact fun h => ⟨(u _ _ _).mpr h.1,fun v i E f => h.2 v i E ((u _ _ _).mp f)⟩

theorem room_b :
    optimum 16 w t D ↔ t=18 ∧ Earned.optimal w 0 16 D :=
  (same_optimum (by decide)).trans (HiddenMinimum.meeting.1.trans HiddenMinimum.meeting.2)

/-- A *real* terminal change can have unchanged pace on a free ring.
    Every compatible assignment at gap 21 that has no tied marked
    inputs includes such a history. -/
theorem genuine (a : TwoEnds.present w 20 D) {μ : Tree}
    (h : Shows μ w) (safe : reads 21 μ) :
    ∃ p ∈ Masks.fibre 20 14 2, 0<μ (true::p) ∧ rate 14 2=rate 21 3 ∧
      Selection.free (indexed 21 (true::p)) := by
  obtain ⟨p,m,g⟩ := real_event (r:=14) (f:=2) h a.1 a.2.2.2 (by unfold armed;decide)
  obtain ⟨l,_,f⟩ := (Masks.member _ _ _ _).mp m
  have mixed : RingJob.marked (indexed 21 (true::p)) := by
    refine ⟨start,?_⟩
    by_contra! no
    have all : indexed 21 (true::p)=fun _ => true := by
      funext i
      exact Bool.eq_true_of_not_eq_false (no i)
    have v := congrArg List.ofFn all
    rw [pack (by simp [l]),List.ofFn_const] at v
    have y := congrArg GapWord.changes v
    rw [changes,f,gap_count,List.count_replicate_self] at y
    omega
  exact ⟨p,m,g,by norm_num [rate],freedom.mp safe _ mixed (by rw [pack (by simp [l])];exact g)⟩

theorem live_control (a : TwoEnds.present w 20 D) :
    (∃ μ, compatible 19 w 20 D μ ∧ reads 21 μ) ∧ ¬sensitive w 20 := by
  have x : design 19 w 20 D := design_iff.mpr ⟨a,by decide,Or.inr (by decide)⟩
  refine ⟨x.2,fun h => ?_⟩
  exact (guard a.1 a.2.2.2).mp h 14 2 (by unfold armed;decide) rfl

end PaceBridge

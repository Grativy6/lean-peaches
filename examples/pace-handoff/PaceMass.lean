import PaceGap
import Hidden

/- A row visibly shrinks. For any compatible hidden tree, that
   shrinkage really is the mass that changes out of the row.
   This is stronger than testing a formal pair of rational numbers. -/
noncomputable section
namespace PaceMass
open Pace GapWord Pattern Flow Hidden Masks Finset
variable {w : Rates} {μ : Tree} {t r f : ℕ}

def moving (μ : Tree) (t r f : ℕ) :=
  ∑ p ∈ fibre t r f, μ (true::p)

theorem exact_mass (h : Shows μ w) (l : r≤t) :
    moving μ t r f=loss w t r f := by
  rw [loss,← h.totals _ _ _ l,← h.totals _ _ _ (by omega : r≤t+1),
    holding t r f l,sum_image (injective false).injOn]
  have g : (∑ p ∈ fibre t r f, μ p) =
      ∑ p ∈ fibre t r f, (μ (false::p)+μ (true::p)) :=
    sum_congr rfl (fun p _ => h.fork p)
  rw [g,sum_add_distrib,add_sub_cancel_left]
  rfl

theorem occurs (h : Shows μ w) (l : r≤t) :
    0<loss w t r f ↔ ∃ p ∈ fibre t r f, 0<μ (true::p) := by
  rw [← exact_mass h l,moving]
  constructor
  · intro a
    obtain ⟨p,m,v⟩ := exists_ne_zero_of_sum_ne_zero a.ne'
    exact ⟨p,m,lt_of_le_of_ne (h.nonneg _) (Ne.symm v)⟩
  exact sum_pos' (fun _ _ => h.nonneg _)

theorem real_event (h : Shows μ w) (a : Law w) (live : 0<w (t+1) (t+1))
    (z : armed t r f) : ∃ p ∈ fibre t r f, 0<μ (true::p) :=
  (occurs h z.2.2.1).mp ((occupied a live z.2.2.1 z.1).mpr z.2.1)

/-- Actual histories may be missing, yet the *entire* guard test
    can be read from two consecutive tables and a pace comparison. -/
theorem agreement (h : Shows μ w) :
    sensitive w t ↔ ∀ p : Word, p.length=t → 0<changes p → changes p<t →
      0<μ (true::p) → rate (last p) (changes p)≠rate (t+1) (changes p+1) := by
  constructor
  · intro s p e x u v
    have l := (in_range p).trans_eq e
    exact s _ _ l x u ((occurs h l).mpr ⟨p,(member _ _ _ _).mpr ⟨e,rfl,rfl⟩,v⟩)
  intro g r f l x u a
  obtain ⟨p,m,b⟩ := (occurs h l).mp a
  obtain ⟨e,rfl,rfl⟩ := (member _ _ _ _).mp m
  exact g p e x u b

theorem final_unit (a : TwoEnds.present w t (TwoEnds.capacity t)) :
    (TwoEnds.capacity t:ℝ)*w (t+1) (t+1)=1 := by
  have g := TwoEnds.total a.1 t
  rw [(Endpoints.tight a).2,Endpoints.amount] at g
  have v : (TwoEnds.capacity t:ℝ)=2^t+1 := by simp [TwoEnds.capacity]
  rw [v] at g ⊢
  have pos : (0:ℝ)<2^t+1 := by positivity
  have z := congrArg (fun x : ℝ => (2^t+1)*x) g
  simp only [mul_add,mul_one_div_cancel pos.ne'] at z
  have p : (0:ℝ)<2^t := by positivity
  apply mul_left_cancel₀ p.ne'
  linarith

theorem packets (h : Shows μ w) (a : TwoEnds.present w t (TwoEnds.capacity t))
    (l : r≤t) :
    (TwoEnds.capacity t:ℝ)*moving μ t r f=(ways r f:ℝ) := by
  rw [exact_mass h l,paid a.1 l,mul_left_comm,final_unit a,mul_one]

theorem close_cases (h : Shows μ w) (a : TwoEnds.present w 18 262145) :
    (262145:ℝ)*moving μ 18 18 17=17 := by
  have g := packets (f:=17) h a (le_refl 18)
  rw [PaceGap.seventeen.2] at g
  norm_num [TwoEnds.capacity] at g
  exact g

end PaceMass

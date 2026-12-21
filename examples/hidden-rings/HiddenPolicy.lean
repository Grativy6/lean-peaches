import Continuations
import ClosingRule

/- Same observed tables. A design team may choose a compatible
   arrangement of histories, or a reader may require a guarantee
   over every such arrangement. Neither request tests divisibility. -/
noncomputable section
namespace HiddenPolicy
open Continuations GapWord Actual Hidden Pattern Flow TwoEnds
variable {μ : Tree} {w : Rates} {n t D : ℕ}

def compatible (n : ℕ) (w : Rates) (t D : ℕ) (μ : Tree) :=
  Shows μ w ∧ counted μ (t+1) D ∧ covers n (t+1) μ

def design (n : ℕ) (w : Rates) (t D : ℕ) :=
  present w t D ∧ ∃ μ, compatible n w t D μ ∧ reads (t+1) μ

def robust (n : ℕ) (w : Rates) (t D : ℕ) :=
  present w t D ∧ (∃ μ, compatible n w t D μ) ∧
    ∀ μ, compatible n w t D μ → reads (t+1) μ

theorem regular (a : present w t D) (l : n<t) :
    compatible n w t D (weight w) := by
  cases t with
  | zero => omega
  | succ t =>
    exact ⟨canonical a.1,canonical_units a.2.1,
      shorter (standard a.2.2.2) (by omega)⟩

theorem all_visible (a : 0<w (t+1) (t+1)) :
    reads (t+1) (weight w) ↔ ∀ x : RingJob.Word (t+1), RingJob.marked x → Selection.free x := by
  rw [freedom]
  refine ⟨fun p x m => p x m ?_, fun p x m _ => p x m⟩
  simpa only [weight,List.ofFn_succ,m.1,last,List.length_cons,List.length_ofFn] using a

theorem robust_iff :
    robust n w t D ↔ ClosingRule.candidate n w t D := by
  rw [robust,ClosingRule.candidate,RingJob.serves,RingJob.covers_iff,Selection.selector_iff]
  constructor
  · rintro ⟨a,⟨μ,_,_,c⟩,g⟩
    have l := length_bound c
    exact ⟨⟨l,(all_visible a.2.2.2).mp (g _ (regular a (by omega)))⟩,a⟩
  rintro ⟨⟨l,b⟩,a⟩
  exact ⟨a,⟨_,regular a (by omega)⟩,fun _ _ => freedom.mpr (fun x m _ => b x m)⟩

theorem design_of_robust (p : robust n w t D) : design n w t D := by
  obtain ⟨a,⟨μ,c⟩,r⟩ := p
  exact ⟨a,μ,c,r _ c⟩

theorem pair (a : present w 1 D) : design 0 w 1 D := by
  refine ⟨a,weight w,regular a (by decide),(all_visible a.2.2.2).mpr ?_⟩
  intro x m i s
  by_contra e
  obtain ⟨j,k⟩ := m.2
  have u : i=1 := (by decide : ∀ i : Fin 2, i≠0 → i=1) _ e
  have z : j≠0 := fun g => Bool.noConfusion ((g ▸ k : x 0=false).symm.trans m.1)
  have v : j=1 := (by decide : ∀ j : Fin 2, j≠0 → j=1) _ z
  have y := congrFun s 0
  simp [RingJob.move,u,m.1,← v,k] at y

theorem design_iff :
    design n w t D ↔ present w t D ∧ n<t ∧ (t+1=2 ∨ (t+1)%2=1) := by
  constructor
  · rintro ⟨a,μ,⟨g,_,c⟩,p⟩
    have l := length_bound c
    refine ⟨a,by omega,?_⟩
    by_contra z
    exact TwiceAround.even_obstacle g a.1 a.2.2.2 (by omega) (by omega) p
  rintro ⟨a,l,g⟩
  rcases g with j|z
  · have u : n=0 := by omega
    have v : t=1 := by omega
    subst n t
    exact pair a
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨μ,b,c,_,m,v⟩ := success z a
    exact ⟨a,μ,⟨b,c,shorter m (by omega)⟩,v⟩

/-- A contract may certify a particular arrangement or rely only on
    the public table. Here is a sharp comparison *without* a prime test. -/
theorem budget (n t : ℕ) :
    (∃ w D, design n w t D) ↔ n<t ∧ (t+1=2 ∨ (t+1)%2=1) := by
  constructor
  · rintro ⟨w,D,z⟩
    exact (design_iff.mp z).2
  intro z
  obtain ⟨w,h⟩ := TwoEnds.sharp t
  exact ⟨w,_,design_iff.mpr ⟨h,z⟩⟩

end HiddenPolicy

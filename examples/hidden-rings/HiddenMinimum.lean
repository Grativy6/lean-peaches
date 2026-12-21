import HiddenPolicy

/- Minimize over all budgets and all deadlines. The case n=0 has
   a two-gap ring. Otherwise parity alone prices the hidden design. -/
noncomputable section
namespace HiddenMinimum
open HiddenPolicy Pattern TwoEnds ClosingRule
variable {n t D : ℕ} {w : Rates}

def cheapest (n : ℕ) (w : Rates) (t D : ℕ) :=
  design n w t D ∧ ∀ v j E, design n v j E → D≤E

def slot (n : ℕ) := if n=0 ∨ n%2=1 then n+1 else n+2

theorem first (n : ℕ) : n<slot n ∧ (slot n+1=2 ∨ (slot n+1)%2=1) ∧
    ∀ t, n<t → (t+1=2 ∨ (t+1)%2=1) → slot n≤t := by
  unfold slot
  split <;> refine ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem realize (n : ℕ) : ∃ w, design n w (slot n) (capacity (slot n)) := by
  obtain ⟨w,h⟩ := TwoEnds.sharp (slot n)
  exact ⟨w,design_iff.mpr ⟨h,(first n).1,(first n).2.1⟩⟩

theorem bound (a : design n w t D) : slot n≤t ∧ capacity (slot n)≤D := by
  obtain ⟨h,l,e⟩ := design_iff.mp a
  have u := (first n).2.2 t l e
  exact ⟨u,((costs _ _).mpr u).trans (TwoEnds.minimum h)⟩

theorem criterion :
    cheapest n w t D ↔ t=slot n ∧ D=capacity t ∧ present w t D := by
  constructor
  · rintro ⟨a,p⟩
    obtain ⟨v,g⟩ := realize n
    have eq := p _ _ _ g
    have l := (costs _ _).mp ((TwoEnds.minimum a.1).trans eq)
    have t0 := le_antisymm l (bound a).1
    exact ⟨t0,le_antisymm (by rwa [t0]) (TwoEnds.minimum a.1),a.1⟩
  rintro ⟨rfl,rfl,h⟩
  exact ⟨design_iff.mpr ⟨h,(first n).1,(first n).2.1⟩,fun _ _ _ a => (bound a).2⟩

theorem attained (n : ℕ) : ∃ w, cheapest n w (slot n) (capacity (slot n)) := by
  obtain ⟨w,h⟩ := realize n
  exact ⟨w,criterion.mpr ⟨rfl,rfl,h.1⟩⟩

theorem end_date (a : cheapest n w t D) : stops w (t+1) := by
  obtain ⟨u,v,p⟩ := criterion.mp a
  have l := (first n).1
  subst D
  exact ⟨by omega,p.2.2.2,fun _ j => Endpoints.no_new p (by omega) j⟩

theorem collision_optimum :
    Earned.optimal w 0 n D ↔ D=capacity (n+2) ∧ present w (n+2) D := by
  constructor
  · intro h
    exact ⟨Earned.exact_cost h,Report.bridge.mp h.1⟩
  rintro ⟨rfl,h⟩
  exact ⟨Report.bridge.mpr h,fun _ _ g => Earned.lower g⟩

theorem coincide (l : 0<n) (e : n%2=0) :
    cheapest n w t D ↔ t=n+2 ∧ Earned.optimal w 0 n D := by
  have z : slot n=n+2 := by simp [slot,e,l.ne']
  rw [criterion,z,collision_optimum]
  exact and_congr_right (fun a => by rw [a])

/-- For 16 observed gaps both room contracts pick exactly the same
    rates and budgets. No use of a prime theorem to compare them. -/
theorem meeting :
    (optimum 16 w t D ↔ cheapest 16 w t D) ∧
    (cheapest 16 w t D ↔ t=18 ∧ Earned.optimal w 0 16 D) := by
  have u : First.first 16 (t+1) ↔ t=18 := by
    refine ⟨fun a => ?_,fun e => by rw [e]; exact First.nineteen⟩
    have x := a.2 _ First.nineteen.1
    have y := First.nineteen.2 _ a.1
    omega
  refine ⟨?_,coincide (by decide) (by decide)⟩
  rw [optimal_iff,u,criterion,show slot 16=18 by decide]
  exact and_congr_right (fun _ => and_comm)

theorem next_trial : (∃ w, cheapest 18 w 20 1048577) ∧
    (∀ w t D, cheapest 18 w t D → t+1=21 ∧ D=1048577 ∧ stops w 21) := by
  refine ⟨attained 18,fun w t D a => ?_⟩
  obtain ⟨g,r,_⟩ := criterion.mp a
  have v : t=20 := g
  subst t
  exact ⟨rfl,r,end_date a⟩

end HiddenMinimum

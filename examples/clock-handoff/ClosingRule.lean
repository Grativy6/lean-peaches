import Endpoints
import First

/- Couple the new handoff to the previously checked clock law.
   t indexes the gap immediately before the proposed final gap.
   Cost is the size of a population of equal-weight cases then.
   We minimize over populations, laws and report horizons at once.
   There is no specified deadline or numerical coupling. -/
noncomputable section
namespace ClosingRule
open Pattern Flow TwoEnds RingJob

def candidate (n : ℕ) (w : Rates) (t D : ℕ) :=
  serves n (t+1) ∧ present w t D

def optimum (n : ℕ) (w : Rates) (t D : ℕ) :=
  candidate n w t D ∧
  ∀ (v : Rates) (s E : ℕ), candidate n v s E → D ≤ E

def stops (w : Rates) (H : ℕ) :=
  0<H ∧ 0<w H H ∧ ∀ j, H≤j → w (j+1) (j+1)=0

variable {n t D : ℕ} {w : Rates}

theorem costs (i j : ℕ) : capacity i ≤ capacity j ↔ i≤j := by
  unfold capacity
  rw [Nat.add_le_add_iff_right]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

theorem same_size (e : optimum n w t D) : D=capacity t := by
  obtain ⟨v,a⟩ := TwoEnds.sharp t
  exact le_antisymm (e.2 v t _ ⟨e.1.1,a⟩) (TwoEnds.minimum e.1.2)

theorem earliest (e : optimum n w t D) : First.first n (t+1) := by
  refine ⟨e.1.1,?_⟩
  intro j p
  cases j with
  | zero => exact False.elim p
  | succ i =>
    obtain ⟨v,r⟩ := TwoEnds.sharp i
    have a := e.2 v i _ ⟨p,r⟩
    rw [same_size e,costs] at a
    omega

theorem optimal_iff :
    optimum n w t D ↔ First.first n (t+1) ∧ present w t D ∧ D=capacity t := by
  refine ⟨fun p => ⟨earliest p,p.1.2,same_size p⟩,?_⟩
  rintro ⟨p,r,e⟩
  refine ⟨⟨p.1,r⟩,?_⟩
  intro v s E h
  have l := p.2 (s+1) h.1
  rw [e]
  exact ((costs t s).mpr (by omega)).trans (TwoEnds.minimum h.2)

theorem construct (p : First.first n (t+1)) :
    ∃ v, optimum n v t (capacity t) := by
  obtain ⟨v,g⟩ := TwoEnds.sharp t
  exact ⟨v,optimal_iff.mpr ⟨p,g,rfl⟩⟩

theorem terminal (e : optimum n w t D) :
    present w t (capacity t) := (same_size e) ▸ e.1.2

theorem ends (e : optimum n w t D) : stops w (t+1) := by
  have u := First.room (earliest e).1
  exact ⟨by omega,e.1.2.2.2.2,fun _ p => Endpoints.no_new (terminal e) (by omega) p⟩

theorem permanent (e : optimum n w t D) {H} (p : t+1≤H) : w H 0=1/(D:ℝ) := by
  have u := First.room (earliest e).1
  rw [Endpoints.remains (terminal e) (by omega) p,Endpoints.amount,same_size e]

theorem ordinary_copies (e : optimum n w t D) {r} (l : r≤n) :
    D*w n r = (↑(2^(t-n):ℕ):ℝ) + if r=0 then 1 else 0 := by
  have m := First.room (earliest e).1
  have f : Single.population n (2^(t-n))=capacity t := by
    rw [Single.population,← pow_add,Nat.add_sub_of_le (by omega : n≤t),capacity]
  rw [same_size e,← f,Endpoints.earlier_plan (terminal e) (by omega : n≤t) l]
  exact Single.cases_at n _ 0 r (Nat.zero_le _) rfl

theorem directly :
    (∃ w, optimum 16 w 18 262145) ∧
    (∀ w t D, optimum 16 w t D → t+1=19 ∧ D=262145 ∧ stops w 19 ∧
      (∀ r, r≤16 → D*w 16 r=if r=0 then (5:ℝ) else 4)) := by
  refine ⟨construct First.nineteen,?_⟩
  intro v i d h
  have g := earliest h
  have p := g.2 _ First.nineteen.1
  have q := First.nineteen.2 _ g.1
  have z : i=18 := by omega
  subst i
  refine ⟨rfl,same_size h,ends h,?_⟩
  intro r l
  rw [ordinary_copies h l]
  split <;> norm_num

end ClosingRule

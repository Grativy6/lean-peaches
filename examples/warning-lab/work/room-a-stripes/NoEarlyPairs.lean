import FlowTotal

noncomputable section
namespace Stripes.Mass
open Finset Density Frequency Flow Phase Window.Settling Window.Roots

variable {k b a D d R g j c m : ℕ}

/-- A region in which all input samples will fit in separate disks
    before the first new pair could disappear. -/
structure Start (k b D g R : ℕ) : Prop where
  depth : 4 ≤ D
  width : g ≤ D
  time : D ≤ R
  fits : k < 2^R
  room : tri D+3*R < 2^g
  same : (places b).card+spent k D=b
  from_here : ∀ x < 2^D, Calm k g x D

theorem start_of_scale (rules : Scale b g c D m) (rem : k%2^m=b)
    (time : D ≤ R) (fit : k < 2^R) (room : tri D+3*R < 2^g) :
    Start k b D g R :=
  ⟨rules.1,rules.2.1,time,fit,room,(agrees_through rules rem).1,(agrees_through rules rem).2⟩

def ready (k D g a d : ℕ) : Prop :=
  Calm k g a d ∧ price k a d ≤ vf k+tri D+3*d

theorem next (ok : Start k b D g R) (atD : D ≤ d) (past : d < R)
    (lo : a < 2^d) (h : ready k D g a d) :
    (2^g ≤ a → ¬ Seed k a d) ∧ ready k D g a (d+1) ∧ ready k D g (a+2^d) (d+1) := by
  have small := h.1.1
  have spare : surplus k a d ≤ 2 := by
    have eq := symbol_eq (k:=k) lo
    unfold samples at eq
    unfold surplus
    split at eq <;> omega
  have prices : price k a (d+1) ≤ vf k+tri D+3*(d+1) ∧
      price k (a+2^d) (d+1) ≤ vf k+tri D+3*(d+1) := by
    have := h.2
    have step := Density.budget k lo
    dsimp only at step
    split at step <;> omega
  have left : a < 2^(d+1) := by rw [pow_succ];omega
  have none (large : 2^g ≤ a) (seed : Seed k a d) : False := by
    have full := charge left ((symbol_zero left).mp seed.2.2)
    have := ok.room
    omega
  have step := calm_step lo (ok.depth.trans atD) (ok.width.trans atD) h.1 none
  exact ⟨none,⟨step.2.1,prices.1⟩,⟨step.2.2,prices.2⟩⟩

theorem before (ok : Start k b D g R) (atD : D ≤ d) (past : d ≤ R) :
    ∀ a < 2^d, ready k D g a d := by
  induction d,atD using Nat.le_induction with
  | base =>
    intro a lo
    exact ⟨ok.from_here a lo,(growth k lo).2.trans (Nat.le_add_right _ _)⟩
  | succ d ge ih =>
    intro a lo
    rw [pow_succ] at lo
    have step (x : ℕ) (h : x < 2^d) := next ok ge past h (ih (by omega) x h)
    by_cases low : a < 2^d
    · exact (step _ low).2.1
    · simpa [Nat.sub_add_cancel (by omega : 2^d ≤ a)] using
        (step (a-2^d) (by omega)).2.2

theorem none_before (ok : Start k b D g R) : NoSeed k g D R :=
  fun _ a ge lt big seed =>
    (next ok ge lt seed.1 (before ok ge lt.le a seed.1)).1 big seed

theorem original (ok : Start k b D g R) :
    (places b).card+spent k R=b := by
  have step := calm_plateau ok.from_here ok.depth ok.width (none_before ok) ok.time
  rw [spent,step]
  exact ok.same

theorem no_pool (ok : Start k b D g R) : pool k (2^g) R=0 := by
  unfold pool Flow.level
  apply sum_eq_zero
  intro a ha
  obtain ⟨small,low⟩ := (before ok ok.time le_rfl a (mem_range.mp ha)).1
  rw [stake]
  split <;> omega

theorem split_limit (ok : Start k b D g R) (lo : a < 2^R) :
    size k a R ≤ 2 := by
  have low := (before ok ok.time le_rfl a lo).1.1
  have eq := symbol_eq (k:=k) lo
  have empty : rank k a R=0 := Nat.div_eq_of_lt ((Nat.sub_le _ _).trans_lt ok.fits)
  unfold samples at eq
  rw [empty] at eq
  split at eq <;> omega

theorem later (ok : Start k b D g R) (ge : R ≤ d) :
    ∀ a < 2^d, size k a d ≤ 2 := by
  induction d,ge using Nat.le_induction with
  | base => exact fun _ h => split_limit ok h
  | succ j ge ih =>
    intro a ha
    rw [pow_succ] at ha
    have step (x : ℕ) (lo : x < 2^j) :
        size k x (j+1)+size k (x+2^j) (j+1) ≤ 2 :=
      (show size k x (j+1)+size k (x+2^j) (j+1) ≤ size k x j from Stripes.split _ _ _).trans
        (ih x lo)
    by_cases l : a < 2^j
    · have := step a l
      omega
    · have h := step (a-2^j) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2^j ≤ a)] at h
      omega

end Stripes.Mass

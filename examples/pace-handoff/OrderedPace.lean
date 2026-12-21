import PaceMeaning

/- Exact monotone compression. There are two steps for every
   possible new pace. At each threshold the encoder gives separate
   values below it, at it and above it. No uniform bin width. -/
noncomputable section
namespace OrderedPace
open Pace PaceTrial Finset

def separate (t : ℕ) (F : ℝ → ℕ) :=
  ∀ r f, armed t r f → F (rate r f) ≠ F (rate (t+1) (f+1))

def fits (t m : ℕ) :=
  ∃ F : ℝ → ℕ, Monotone F ∧ (∀ x, F x<m) ∧ separate t F

def mark (p x : ℝ) : ℕ := if x<p then 0 else if x=p then 1 else 2

def code (t : ℕ) (x : ℝ) := ∑ i∈range (t-1), mark (rate (t+1) (i+2)) x

theorem increases (p : ℝ) : Monotone (mark p) := by
  intro x y h
  rcases lt_trichotomy x p with v|v|v
  · simp [mark,v]
  · subst x
    simp [mark,not_lt_of_ge h]
    split <;> decide
  have j := v.trans_le h
  simp [mark,v.not_gt,v.ne',j.not_gt,j.ne']

theorem across {p x : ℝ} (e : x<p) : mark p x<mark p p := by simp [mark,e]

theorem beyond {p x : ℝ} (e : p<x) : mark p p<mark p x := by
  simp [mark,e.not_gt,e.ne']

theorem ordered (t) : Monotone (code t) :=
  fun _ _ e => sum_le_sum fun _ _ => increases _ e

theorem range_bound (t : ℕ) (x : ℝ) : code t x<2*(t-1)+1 := by
  have v := sum_le_card_nsmul (range (t-1)) (fun i => mark (rate (t+1) (i+2)) x) 2
    (by intro i _;unfold mark;split_ifs <;> decide)
  rw [card_range,smul_eq_mul,mul_comm] at v
  exact Nat.lt_succ_of_le v

theorem reads {t : ℕ} (v : visible t) : separate t (code t) := by
  intro r f a
  have d := mt (equal a).mp (v _ _ a)
  have m : f-1∈range (t-1) := mem_range.mpr (by have := a.1;have := a.2.2.2;omega)
  have q : f-1+2=f+1 := by have := a.1;omega
  rcases lt_or_gt_of_ne d with l|l
  · apply ne_of_lt
    apply sum_lt_sum (fun _ _ => increases _ l.le)
    exact ⟨_,m,by rw [q]; exact across l⟩
  apply ne_of_gt
  apply sum_lt_sum (fun _ _ => increases _ l.le)
  exact ⟨_,m,by rw [q];exact beyond l⟩

end OrderedPace

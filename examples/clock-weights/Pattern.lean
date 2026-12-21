import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- A gap is either a hold or a change. After n gaps, r is the index
   of the last change (0 if none), f the number of changes. -/
noncomputable section
namespace Pattern
open Finset

def ways : ℕ → ℕ → ℕ
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 0
  | r+1,f+1 => r.choose f

theorem absent {r f : ℕ} (h : r<f) : ways r f=0 := by
  cases r <;> cases f <;> simp only [ways] <;> first | omega | exact Nat.choose_eq_zero_of_lt (by omega)

theorem diagonal (i : ℕ) : ways i i=1 := by
  cases i <;> simp [ways]

theorem columns (n f : ℕ) :
    ∑ r ∈ range (n+1), ways r f = n.choose f := by
  induction n generalizing f with
  | zero => cases f <;> simp [ways]
  | succ n ih =>
    rw [sum_range_succ,ih]
    cases f with
    | zero => simp [ways]
    | succ f => rw [ways,Nat.choose_succ_succ,Nat.add_comm]

def size : ℕ → ℕ
  | 0 => 1
  | r+1 => 2^r

theorem rows (r : ℕ) : ∑ f ∈ range (r+1), ways r f = size r := by
  cases r with
  | zero => simp [ways,size]
  | succ r => rw [sum_range_succ']; simp [ways,Nat.sum_range_choose,size]

theorem total (n : ℕ) : ∑ r ∈ range (n+1), size r = 2^n := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [sum_range_succ,ih,size,pow_succ]
    omega

abbrev Rates := ℕ → ℕ → ℝ
abbrev Clock := ℕ → ℕ → ℕ → ℝ

/-- One common weight per pattern within a given last-change row.
    No equality across rows, times or the two continuations is assumed. -/
def cell (w : Rates) (n r f : ℕ) : ℝ := (ways r f:ℝ)*w n r

/-- Local formulation: toggle just one of the r-1 earlier gaps.
    A mask with f total changes has r-f upward edges. A mask of
    weight f+1 has f reverse edges. -/
def symmetric (M : Clock) :=
  ∀ n r : ℕ, r≤n → ∀ f : ℕ, 0<f → f<r →
    (f:ℝ) * M n r (f+1) = ((r-f:ℕ):ℝ) * M n r f

theorem toggle (w : Rates) : symmetric (cell w) := by
  intro n r _ f l u
  cases r with
  | zero => omega
  | succ r =>
    cases f with
    | zero => omega
    | succ f =>
      have h : (r.choose (f+1):ℝ) * (↑(f+1:ℕ):ℝ) =
          (r.choose f:ℝ) * (↑(r-f:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq r f
      simp only [cell,ways,Nat.succ_sub_succ_eq_sub]
      rw [← mul_assoc,mul_comm (↑(f+1:ℕ):ℝ),h]
      ring

def rates (M : Clock) (n r : ℕ) := if r=0 then M n 0 0 else M n r 1

theorem from_toggle {M : Clock} (h : symmetric M) {n r f} (l : r≤n) (u : f≤r)
    (p : 0<f) : M n r f=cell (rates M) n r f := by
  induction f with
  | zero => omega
  | succ f ih =>
    by_cases e : f=0
    · subst f
      cases r with
      | zero => omega
      | succ r => simp [cell,rates,ways]
    have v := h n r l f (by omega) u
    rw [ih (by omega) (by omega)] at v
    have g := toggle (rates M) n r l f (by omega) u
    have pos : (0:ℝ)<f := by exact_mod_cast (show 0<f by omega)
    exact mul_left_cancel₀ (ne_of_gt pos) (v.trans g.symm)

theorem quiet (M : Clock) (n : ℕ) : M n 0 0=cell (rates M) n 0 0 := by
  simp [cell,rates,ways]

/-- The incoming mass at a new f+1 is exactly the lost mass at f.
    Indices outside the triangle have zero mass in cell. -/
def conserves (M : Clock) :=
  ∀ n f, f≤n →
    M (n+1) (n+1) (f+1) =
      ∑ r ∈ range (n+1), (M n r f - M (n+1) r f)

def column (n f : ℕ) (v : ℕ → ℝ) :=
  ∑ r ∈ range (n+1), (ways r f:ℝ)*v r

theorem constant (n f : ℕ) (c : ℝ) :
    column n f (fun _ => c) = (n.choose f:ℝ)*c := by
  rw [column,← sum_mul,← Nat.cast_sum,columns]

theorem edge (n : ℕ) (v : ℕ → ℝ) : column n n v = v n := by
  unfold column
  rw [sum_range_succ,diagonal]
  have z : ∑ r ∈ range n, (ways r n:ℝ)*v r=0 := by
    exact sum_eq_zero (fun r h => by simp [absent (mem_range.mp h)])
  simp [z]

/-- The triangular system is injective. We recover its rows starting
    from the only row capable of contributing at the highest count. -/
theorem injective {n} (v u : ℕ → ℝ)
    (h : ∀ f, f≤n → column n f v=column n f u) : ∀ r, r≤n → v r=u r := by
  induction n with
  | zero =>
    intro r l
    have e := h 0 (by omega)
    rw [edge,edge] at e
    rwa [show r=0 by omega]
  | succ n ih =>
    have e := h (n+1) (by omega)
    rw [edge,edge] at e
    intro r l
    by_cases d : r=n+1
    · rwa [d]
    refine ih ?_ r (by omega)
    intro f p
    have t := h f (by omega)
    unfold column at *
    rw [sum_range_succ,sum_range_succ (n:=n+1) (f:=fun i => (ways i f:ℝ)*u i),e] at t
    exact add_right_cancel t

/-- The clock flows imply this rule. -/
def step (w : Rates) := ∀ n r, r≤n → w n r = w (n+1) r + w (n+1) (n+1)

theorem transport (w : Rates) : conserves (cell w) ↔ step w := by
  constructor
  · intro h n r p
    have e : (w n r - w (n+1) r) = w (n+1) (n+1) := by
      apply injective (n:=n) (fun i => w n i-w (n+1) i) (fun _ => w (n+1) (n+1)) _ r p
      intro f l
      rw [constant]
      have t := h n f l
      simp only [cell,show ways (n+1) (f+1)=n.choose f from rfl] at t
      simp only [column,mul_sub]
      exact t.symm
    linarith
  · intro g n f p
    simp only [cell,show ways (n+1) (f+1)=n.choose f from rfl]
    rw [← constant]
    unfold column
    refine sum_congr rfl ?_
    intro r l
    rw [g n r (Nat.le_of_lt_succ (mem_range.mp l))]
    ring

end Pattern

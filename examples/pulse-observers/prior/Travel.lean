import Drops

/- A pulse has one of three motions. Index zero is pulse 1. Prove the
   schedule from the input law, including the ± one ppb uncertainty. -/
noncomputable section
namespace Travel
open Bucket Drain Tubes Leaky Cross

inductive Mode where
  | dry
  | slope
  | full
  deriving DecidableEq

def plan (i : ℕ) : Mode :=
  if i = 1 ∨ i = 14 ∨ i = 16 then .slope
  else if i % 2 = 1 then .full else .dry

def stroke (i : ℕ) := decide (plan i ≠ .dry)
def permitted (t : ℕ → ℝ) := wiggle 1000 t
def source (f : ℝ) := f = a ∨ f = b

def region : Mode → ℝ → ℝ → Prop
  | .dry, t, x => x ≤ t
  | .slope, t, x => t < x ∧ x < t+0.04
  | .full, t, x => t+0.04 ≤ x

def safe : Mode → Box → Bool
  | .dry, z => decide (z.u+1000 ≤ S)
  | .slope, z => decide (S+1000 < z.l) && decide (z.u+1000 < S+40000000000)
  | .full, z => decide (S+40000000000+1000 ≤ z.l)

theorem safe_region {m : Mode} {z : Box} {u t : ℝ}
    (s : safe m z = true) (p : holds z u) (h : |t-1| ≤ rate 1000) : region m t u := by
  obtain ⟨l,r⟩ := p
  norm_num only [S,Nat.cast_ofNat] at l r
  norm_num [rate,S,abs_le] at h
  cases m with
  | dry =>
    have upper : (z.u:ℝ)+1000 ≤ 1000000000000 := by
      exact_mod_cast of_decide_eq_true (show decide (z.u+1000 ≤ 1000000000000) = true from s)
    exact show u ≤ t by linarith [h.1]
  | slope =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp s
    have lower : (1000000001000:ℝ) < z.l := by
      exact_mod_cast (show 1000000001000 < z.l from of_decide_eq_true lo)
    have upper : (z.u:ℝ)+1000 < 1040000000000 := by
      exact_mod_cast (show z.u+1000 < 1040000000000 from of_decide_eq_true hi)
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  | full =>
    have lower : (1040000001000:ℝ) ≤ z.l := by
      exact_mod_cast of_decide_eq_true (show decide (1040000001000 ≤ z.l) = true from s)
    exact show t+0.04 ≤ u by linarith [h.2]

def test : ℕ → ℕ → Box → Box → Bool
  | 0, _, _, _ => true
  | n+1, i, x, y =>
    (safe (plan i) (raw splitRate A x) && safe (plan i) (raw splitRate B y)) &&
    test n (i+1) (nextBox 25 1000 A x) (nextBox 25 1000 B y)

theorem confirmed : test 17 0 point point = true := by decide +kernel

theorem test_ok {n i : ℕ} {x y : Box} (s : test n i x y = true)
    {t : ℕ → ℝ} (h : permitted t) (p : pair 25 t t i x y)
    {j : ℕ} (lo : i ≤ j) (hi : j < i+n) {f : ℝ} (hf : source f) :
    region (plan j) (t j) (input 25 f t j) := by
  induction n generalizing i x y with
  | zero => omega
  | succ n ih =>
    obtain ⟨current,more⟩ := Bool.and_eq_true_iff.mp s
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp current
    rcases lo.eq_or_lt with eq|later
    · subst j
      rcases hf with rfl|rfl
      · exact safe_region a₁ (raw_ok price_a p.1) (h i)
      · exact safe_region b₁ (raw_ok price_b p.2) (h i)
    · exact ih more (advance (by norm_num [lawful,S]) h h p) later (by omega)

theorem schedule {t : ℕ → ℝ} (h : permitted t) {i : ℕ} (hi : i < 17)
    {f : ℝ} (hf : source f) : region (plan i) (t i) (input 25 f t i) :=
  test_ok confirmed h (init 25 t t) (Nat.zero_le i) hi hf

def act : Mode → ℝ → ℝ → ℝ
  | .dry, _, x => x
  | .slope, t, x => 25*t-24*x
  | .full, _, x => x-1

theorem behavior {m : Mode} {u t : ℝ} (p : region m t u) :
    (0 < release 25 t u ↔ m ≠ .dry) ∧ keep 25 t u = act m t u := by
  cases m with
  | dry =>
    have l : u-t ≤ 0 := sub_nonpos.mpr p
    norm_num [keep,release,act,max_eq_left l]
  | slope =>
    obtain ⟨h,k⟩ := p
    have l : 0 ≤ u-t := by linarith
    have r : 25*(u-t) ≤ 1 := by linarith
    simp only [keep,release,act,max_eq_right l,min_eq_right r]
    exact ⟨iff_of_true (by linarith) (by decide),by ring⟩
  | full =>
    have k : t+0.04 ≤ u := p
    have l : 0 ≤ u-t := by linarith
    have r : 1 ≤ 25*(u-t) := by linarith
    norm_num [keep,release,act,max_eq_right l,min_eq_left r]

theorem moved {t : ℕ → ℝ} (h : permitted t) {i : ℕ} (hi : i < 17)
    {f : ℝ} (hf : source f) :
    0 < release 25 (t i) (input 25 f t i) ↔ stroke i = true := by
  rw [stroke,decide_eq_true_eq]
  exact (behavior (schedule h hi hf)).1

theorem level {t : ℕ → ℝ} (h : permitted t) {i : ℕ} (hi : i < 17)
    {f : ℝ} (hf : source f) :
    states 25 f t (i+1) = act (plan i) (t i) (speed * states 25 f t i + f) := by
  rw [next]
  exact (behavior (schedule h hi hf)).2

theorem movements : ((List.range 17).filter stroke).map (·+1) =
    [2,4,6,8,10,12,14,15,16,17] := by decide +kernel

end Travel

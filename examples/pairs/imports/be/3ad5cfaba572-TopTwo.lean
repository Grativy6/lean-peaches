import Threshold

/- Retain just the two leading coefficients through integer division.
   Compare Room B's PolynomialRows.v, which keeps one more coefficient. -/
namespace Short
open Window Window.K Window.Warning Window.Difference Finset

def shape : ℕ → ℤ → ℤ → (ℕ → ℤ) → Prop
  | 0, a, _, f => ∀ x, f x = a
  | d+1, a, b, f => (d=0 → f 0=b) ∧ ∀ t : ℕ, ∃ g : ℕ → ℤ,
      shape d a (b+a*t) g ∧ ∀ x, f x-f t=((x:ℤ)-t)*g x

theorem pad {d : ℕ} {a b f} (h : shape d a b f) : shape (d+1) 0 a f := by
  induction d generalizing b f with
  | zero =>
    rw [shape] at h
    refine ⟨fun _ => h 0, fun t => ⟨fun _ => 0,fun _ => rfl,fun x => ?_⟩⟩
    simp only [h]; ring
  | succ d ih =>
    refine ⟨by simp,fun t => ?_⟩
    obtain ⟨g,G,e⟩ := h.2 t
    exact ⟨g,by simpa using ih G,e⟩

theorem combine {d : ℕ} {a b f u v g} (r : ℤ) (h : shape d a b f) (j : shape d u v g) :
    shape d (a+r*u) (b+r*v) (fun x => f x+r*g x) := by
  induction d generalizing b v f g with
  | zero =>
    rw [shape] at *
    simp [h,j]
  | succ d ih =>
    refine ⟨fun e => by dsimp; rw [h.1 e,j.1 e],fun t => ?_⟩
    obtain ⟨p,P,c⟩ := h.2 t
    obtain ⟨q,Q,e⟩ := j.2 t
    refine ⟨fun x => p x+r*q x,?_,?_⟩
    · rw [show b+r*v+(a+r*u)*t=b+a*t+r*(v+u*t) by ring]
      exact ih P Q
    · intro x
      dsimp
      linear_combination c x + r * e x

theorem attach {d : ℕ} {a b f} (s : ℤ) (h : shape d a b f) (z : d=0 → b=0) :
    shape (d+1) a (b-a*s) (fun x => (x-s)*f x) := by
  refine ⟨?_,fun t => ?_⟩
  · intro e
    subst d
    rw [shape] at h
    dsimp; rw [z rfl,h]; simp [mul_comm]
  cases d with
  | zero =>
    rw [shape] at h
    refine ⟨fun _ => a,fun _ => rfl,fun x => ?_⟩
    simp only [h]; ring
  | succ d =>
    obtain ⟨g,G,e⟩ := h.2 t
    refine ⟨fun x => f x + (t-s)*g x,?_,fun x => ?_⟩
    · rw [show b-a*s+a*t=b+(t-s)*a by ring]
      simpa using combine (t-s) h (pad G)
    · linear_combination (t-s) * e x

def before (k : ℕ) : ℤ := -((k.choose 2 : ℕ) : ℤ)
def row (k n : ℕ) : ℤ := (k.factorial : ℤ) * ways n k
def term (k n : ℕ) : ℤ := n.descFactorial k

theorem column (k : ℕ) : shape k 1 (before k) (term k) := by
  induction k with
  | zero => intro n; simp [term]
  | succ k ih =>
    have e : term (k+1) = fun n : ℕ => ((n:ℤ)-k)*term k n := by
      ext n
      by_cases h : k ≤ n
      · simp [term,Nat.descFactorial_succ,Nat.cast_sub h]
      · have t := Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)
        simp [term,Nat.descFactorial_succ,t]
    have u : before (k+1) = before k-1*k := by
      simp [before,Nat.choose_succ_succ' k 1]
      ring
    rw [e,u]
    exact attach k ih (fun h => by subst k;decide)

theorem monic (k : ℕ) : shape k 1 (before k+k) (row k) := by
  induction k with
  | zero => intro x; simp [row,zero_limit]
  | succ k ih =>
    have e : row (k+1) = fun n => term (k+1) n + ↑(k+1:ℕ)*row k n := by
      ext n
      simp only [row,term,Nat.descFactorial_eq_factorial_mul_choose,increment,
        to_choose,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
      ring
    rw [e]
    simpa using combine (↑(k+1:ℕ)) (column (k+1)) (pad ih)

end Short

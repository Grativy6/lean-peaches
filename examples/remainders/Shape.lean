import CleanPeaches.Translation.Residue
import Mathlib.Tactic

/-! Classify changes of the numeric target which preserve the ability
to ask any positive modulus on any finite population. -/
namespace PrimeWorkshop.Shape
open CleanPeaches.Residue

def Safe (f : ℕ → ℕ) := ∀ xs ys : List ℕ,
  summarize xs = summarize ys → summarize (xs.map f) = summarize (ys.map f)

def Affine (f : ℕ → ℕ) := ∃ a b : ℕ, ∀ n, f n = a*n+b
def EqualSteps (f : ℕ → ℕ) := ∃ d : ℕ, ∀ n, gap (f n) (f (n+1)) = d
def Four (f : ℕ → ℕ) := EqualSteps f ∧ ∀ n, f (n+4) = f n

theorem two (x y : ℕ) : summarize [x,y] = some (make (gap x y) x) := by
  simp [summarize,merge,put,make]

theorem translated_pairs {f : ℕ → ℕ} (h : Safe f) (n x y : ℕ) (e : x % n = y % n) :
    gap (f x) (f (x+n)) = gap (f y) (f (y+n)) := by
  have eq : summarize [x,x+n] = summarize [y,y+n] := by
    rw [two,two,show gap x (x+n) = n by unfold gap;omega,
      show gap y (y+n) = n by unfold gap;omega]
    exact congrArg some (Class.ext rfl e)
  have post := h _ _ eq
  simp only [List.map_cons,List.map_nil,two,Option.some.injEq] at post
  exact congrArg Class.period post

theorem steps {f : ℕ → ℕ} (h : Safe f) : EqualSteps f :=
  ⟨gap (f 0) (f 1),fun x => translated_pairs h 1 x 0 (by omega)⟩

/-- A turn forces the entire parity class of its endpoints to coincide. -/
theorem turns {f : ℕ → ℕ} (h : Safe f) (i : ℕ) (rev : f i = f (i+2)) :
    Four f := by
  have localTurn (n : ℕ) (same : n%2 = i%2) : f n = f (n+2) := by
    have e := translated_pairs h 2 n i same
    unfold gap at e
    omega
  refine ⟨steps h,?_⟩
  intro n
  by_cases e : n%2 = i%2
  · exact ((localTurn n e).trans (localTurn (n+2) (by omega))).symm
  have turn := localTurn (n+1) (by omega)
  have twoStep := translated_pairs h 2 n (n+2) (by omega)
  obtain ⟨d,s⟩ := steps h
  have s₀ := s n
  have s₁ := s (n+1)
  have s₃ := s (n+3)
  have d1 : gap (f n) (f (n+1)) = d := s₀
  have d2 : gap (f (n+1)) (f (n+2)) = d := s₁
  have d3 : gap (f (n+3)) (f (n+4)) = d := s₃
  have chord : gap (f n) (f (n+2)) = gap (f (n+2)) (f (n+4)) := twoStep
  have same : f (n+1) = f (n+3) := turn
  unfold gap at chord d1 d2 d3
  omega

/-- A descending step would force descent forever if no turn exists. -/
theorem uphill {f : ℕ → ℕ} (h : EqualSteps f) (straight : ∀ i, f i ≠ f (i+2)) :
    Affine f := by
  obtain ⟨d,step⟩ := h
  have never (i : ℕ) : f i ≤ f (i+1) := by
    by_contra! drop
    have fall (t : ℕ) : f (i+t+1) < f (i+t) ∧ f (i+t)+t ≤ f i := by
      induction t with
      | zero => exact ⟨drop,le_rfl⟩
      | succ t ih =>
        have ne := straight (i+t)
        have now := step (i+t)
        have later := step (i+t+1)
        unfold gap at now later
        have a : f (i+t) ≠ f (i+t+1+1) := ne
        change f (i+t+1+1) < f (i+t+1) ∧ f (i+t+1)+(t+1) ≤ f i
        omega
    have := fall (f i + 1)
    omega
  refine ⟨d,f 0,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step n
    have le := never n
    unfold gap at h
    rw [Nat.mul_succ]
    omega

theorem necessity {f : ℕ → ℕ} (h : Safe f) : Affine f ∨ Four f := by
  by_cases t : ∃ i, f i = f (i+2)
  · obtain ⟨x,hx⟩ := t
    exact Or.inr (turns h x hx)
  · exact Or.inl (uphill (steps h) (fun i => fun e => t ⟨i,e⟩))

end PrimeWorkshop.Shape

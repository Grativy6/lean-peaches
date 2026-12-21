import Earned

/- Conditional change probabilities with no access to age. Only the
   never-changed and changed-first-then-held readings are used in the
   rigidity argument. At zero mass we multiply instead of dividing. -/
noncomputable section
namespace Stationary
open Pattern Flow Settlement GapWord Earned
variable {w : Rates}

/-- A fixed action at one row. The identical amount released from every
    old pattern is forced by the clock flow, not by this definition. -/
def constant (w : Rates) (r : ℕ) (x : ℝ) :=
  ∀ n, r≤n → w (n+1) (n+1) = x * w n r

/-- An autonomous randomized action, seeing only current clock values.
    The conditional probability rule is tested on every binary prefix. -/
def byClocks (w : Rates) :=
  ∃ p : ℕ × ℕ → ℝ, ∀ u : Word, weight w (true::u) = p (clocks u) * weight w u

theorem holds (n : ℕ) (u : Word) :
    clocks (List.replicate n false ++ u) = clocks u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem seen (a : byClocks w) : ∃ p q, constant w 0 p ∧ constant w 1 q := by
  obtain ⟨p,h⟩ := a
  refine ⟨p (clocks []),p (clocks [true]),?_,?_⟩
  · intro n _
    have e := h (List.replicate n false ++ [])
    have l := congrArg Prod.fst (holds n [])
    change last _ = 0 at l
    rw [holds,weight,weight,last,l] at e
    simpa using e
  intro n l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have e := h (List.replicate m false ++ [true])
  have q := congrArg Prod.fst (holds m [true])
  change last _ = 1 at q
  rw [holds,weight,weight,last,q] at e
  simpa using e

/-- A purely finite test at three successive gaps. -/
theorem three (a : Law w) {p q : ℝ}
    (e₁ : w 1 1 = p * w 0 0) (e₂ : w 2 2 = p * w 1 0)
    (e₃ : w 3 3 = p * w 2 0) (f₂ : w 2 2 = q * w 1 1)
    (f₃ : w 3 3 = q * w 2 1) :
    p=0 ∨ p=1 ∨ p=1/2 := by
  rw [a.start,mul_one] at e₁
  have c₀ := Flow.split a 0 0 le_rfl
  rw [a.start] at c₀
  have u : w 1 0 = 1-p := by linarith
  by_cases z : p = 0
  · exact .inl z
  have qv : q=1-p := by
    apply mul_right_cancel₀ z
    linarith [congrArg (p * ·) u,congrArg (q * ·) e₁]
  have w₂ : w 2 2 = p*(1-p) := by rw [e₂,u]
  have x : w 2 0 = (1-p) - p*(1-p) := by
    linarith [Flow.split a 1 0 (by decide)]
  have y : w 2 1 = p - p*(1-p) := by
    linarith [Flow.split a 1 1 le_rfl]
  rw [x] at e₃
  rw [qv,y] at f₃
  have g : p*(1-p)*(1-2*p)=0 := by linarith only [e₃,f₃]
  rcases mul_eq_zero.mp g with h|h
  · exact .inr (.inl (by linarith only [(mul_eq_zero.mp h).resolve_left z]))
  exact .inr (.inr (by linarith only [h]))

theorem same_rows {v : Rates} (a : Law w) (b : Law v) {p : ℝ}
    (x : constant w 0 p) (y : constant v 0 p) :
    ∀ n r, r≤n → w n r = v n r := by
  intro n
  induction n with
  | zero =>
    intro r l
    rw [show r=0 by omega,a.start,b.start]
  | succ n ih =>
    intro r l
    have e : w (n+1) (n+1) = v (n+1) (n+1) := by
      rw [x n (by omega),y n (by omega),ih 0 (by omega)]
    rcases eq_or_lt_of_le l with eq|lt
    · rwa [eq]
    have le : r ≤ n := by omega
    linarith only [Flow.split a n r le,Flow.split b n r le,ih r le,e]

def sameTable (u v : Rates) := ∀ n r, r≤n → u n r=v n r

theorem rigid (a : Law w) (obs : byClocks w) :
    sameTable w (stop 0) ∨ sameTable w (stop 1) ∨ sameTable w (fun n _ => fair n) := by
  obtain ⟨p,q,h,k⟩ := seen obs
  rcases three a (h 0 le_rfl) (h 1 (by decide)) (h 2 (by decide))
      (k 1 le_rfl) (k 2 (by decide)) with rfl|rfl|rfl
  · left
    exact same_rows a (legal 0) h (by intro n _;simp [stop])
  · right;left
    apply same_rows a (legal 1) h
    intro n _
    cases n <;> simp [stop,size,fair]
  right;right
  apply same_rows a fair_law h
  intro n _
  simp [fair,pow_succ,mul_comm]

theorem boundary (a : Law w) (obs : byClocks w) {T} (cut : stops w T) : T=1 := by
  rcases rigid a obs with q|q|q
  · have z : w T T=0 := by
      rw [q T T le_rfl]
      simp [stop,cut.1.ne']
    exact (cut.2.1.ne' z).elim
  · by_contra ne
    have z : w T T=0 := by
      rw [q T T le_rfl]
      simp [stop,ne,show ¬T<1 by have := cut.1;omega]
    exact cut.2.1.ne' z
  have e := q (T+1) (T+1) le_rfl
  exact ((Flow.pos _).ne' (e.symm.trans (cut.2.2 T le_rfl))).elim

end Stationary

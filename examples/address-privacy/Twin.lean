import Overlap

/- Two schedules, possibly with slack. Each has at least the required
   counts and they never share a label at a common boundary. -/
namespace Twin
open Turns
variable {k n : Nat}

def apart (n : Nat) (d : Fin k → Nat) :=
  ∃ s r : Nat → Fin k, legal s n ∧ legal r n ∧
    (∀ a, d a ≤ uses s n a) ∧ (∀ a, d a ≤ uses r n a) ∧
    ∀ t, t<n → s t ≠ r t

theorem turn {d : Fin k → Nat} (hk : 2≤k) (room : Counts.total d ≤ n)
    (cap : ∀ i, 2*d i ≤ n+1)
    (balanced : ∀ s, legal s n → (∀ i, d i ≤ uses s n i) → ∀ i, 2*uses s n i ≤ n) :
    apart n d := by
  obtain ⟨u,h,l⟩ := (criterion hk _ _).mpr ⟨room,cap⟩
  obtain ⟨s,g,e⟩ := Round.circular h (balanced _ h l)
  obtain ⟨p,q,w⟩ := Overlap.rotation g
  exact ⟨s,_,g.1,p,by rw [e];exact l,by rw [q,e];exact l,w⟩

def add (s : Nat → Fin k) (n : Nat) (a : Fin k) (t : Nat) := if t=n then a else s t

theorem append {d : Fin k → Nat} {s : Nat → Fin k} (l : legal s n)
    (h : ∀ i, d i ≤ uses s n i) {a} (e : 0<n → s (n-1) ≠ a) :
    legal (add s n a) (n+1) ∧ ∀ i, d i ≤ uses (add s n a) (n+1) i := by
  have p : ∀ t, t<n → add s n a t=s t := fun i r => ite_eq_right (by omega)
  constructor
  · intro t w
    rw [p _ (by omega)]
    by_cases v : t+1=n
    · rw [v,show add s n a n=a by simp [add],show t=n-1 by omega]
      exact e (by omega)
    rw [p _ (by omega)]
    exact l t (by omega)
  intro i
  rw [uses,Turns.agree p]
  exact Nat.le_trans (h i) (Nat.le_add_right _ _)

/-- Extend the two schedules by trading their last marks. -/
theorem grow (hk : 2≤k) {d : Fin k → Nat} (p : apart n d) : apart (n+1) d := by
  obtain ⟨s,r,u,v,g,h,w⟩ := p
  have pair : ∃ a b : Fin k, a≠b ∧ (0<n → s (n-1)≠a) ∧ (0<n → r (n-1)≠b) := by
    by_cases pos : 0<n
    · have q := w (n-1) (by omega)
      exact ⟨_,_,q.symm,fun _ => q,fun _ => q.symm⟩
    let z : Fin k := ⟨0,by omega⟩
    exact ⟨_,z,Counts.changes hk z,fun x => (pos x).elim,fun x => (pos x).elim⟩
  obtain ⟨a,b,q,l,m⟩ := pair
  obtain ⟨p₁,f₁⟩ := append u g l
  obtain ⟨p₂,f₂⟩ := append v h m
  refine ⟨_,_,p₁,p₂,f₁,f₂,?_⟩
  intro t e
  by_cases eq : t=n
  · subst t
    simpa [add] using q
  simpa [add,eq] using w t (by omega)

theorem pair (hk : 2≤k) {d : Fin k → Nat} (room : Counts.total d ≤ n)
    (max : ∀ i, 2*d i ≤ n) : apart n d := by
  by_cases tight : Counts.total d=n
  · refine turn hk room (fun i => Nat.le_trans (max i) (Nat.le_succ _)) ?_
    intro s _ p
    have e := Counts.same p (tight.trans (Turns.sum s n).symm)
    rwa [← e]
  by_cases even : n%2=0
  · refine turn hk room (fun i => Nat.le_trans (max i) (Nat.le_succ _)) ?_
    intro s p _ i
    have q := Turns.spaced p i
    omega
  cases n with
  | zero => omega
  | succ n =>
    refine grow hk (turn hk (by omega) max ?_)
    intro s p _ i
    have q := Turns.spaced p i
    omega

theorem necessary {d : Fin k → Nat} (p : apart n d) :
    Counts.total d ≤ n ∧ ∀ i, 2*d i ≤ n := by
  obtain ⟨s,r,_,_,a,b,q⟩ := p
  have u : ∀ t, t≤n → ∀ i, uses s t i + uses r t i ≤ t := by
    intro t
    induction t with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ t ih =>
      intro w i
      have g := ih (by omega) i
      have diff := q t w
      simp only [uses,Counts.unit]
      split <;> split <;> omega
  refine ⟨Nat.le_trans (Counts.le a) (Nat.le_of_eq (Turns.sum s n)),?_⟩
  intro i
  have := u n (Nat.le_refl _) i
  have := a i
  have := b i
  omega

end Twin

import Readings

/- Condition on the final label. A yes/no test of the last change
   alone can realize every dyadic mass on a fair binary message.
   This result has no empirical constant as an input. -/
namespace OneClock
open Pascal Arrival

def count {k} (a : Fin k) (n : Nat) (pick : Nat → Bool) :=
  tally n fun w => if pick (since a w) then 1 else 0

theorem base {k} (a : Fin k) (pick : Nat → Bool) :
    count a 0 pick = if pick 0 then 1 else 0 := rfl

theorem next {k} (a : Fin k) (n : Nat) (p q : Nat → Bool)
    (old : ∀ t, t≤n → q t=p t) :
    count a (n+1) q=count a n p + (if q (n+1) then (k-1)*k^n else 0) := by
  rw [count,tally]
  refine (split_at a _ (x:=count a n p) (y:=k^n * (if q (n+1) then 1 else 0)) ?_ ?_).trans ?_
  · apply Pascal.ext
    intro w e
    have lim := index a w
    simp [since,old _ (Nat.le_trans lim (Nat.le_of_eq e))]
  · intro b e
    rw [← Pascal.all]
    apply Pascal.ext
    intro w l
    simp [since,e,l]
  split <;> simp_all

theorem binary (a : Fin 2) (n : Nat) (p q : Nat → Bool)
    (old : ∀ t, t≤n → q t=p t) :
    count a (n+1) q=count a n p + (if q (n+1) then 2^n else 0) := by
  simpa using next a n p q old

theorem range (a : Fin 2) (n : Nat) (m : Nat) :
    (∃ p : Nat → Bool, count a n p=m) ↔ m≤2^n := by
  induction n generalizing m with
  | zero =>
    constructor
    · rintro ⟨p,rfl⟩
      rw [base,Nat.pow_zero]
      split <;> omega
    intro h
    by_cases e : m=0
    · subst m;exact ⟨fun _ => false,rfl⟩
    have u : m=1 := by rw [Nat.pow_zero] at h;omega
    subst m;exact ⟨fun _ => true,rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ]
    constructor
    · rintro ⟨p,rfl⟩
      have v := (ih (count a n p)).mp ⟨p,rfl⟩
      rw [binary a n p p (fun _ _ => rfl)]
      split <;> omega
    intro h
    let v := if m≤2^n then 0 else 2^n
    have l : m-v≤2^n := by unfold v; split <;> omega
    obtain ⟨p,e⟩ := (ih _).mpr l
    let q := fun i => if i=n+1 then decide (2^n<m) else p i
    have old : ∀ i, i≤n → q i=p i := fun i w => ite_eq_right (by omega)
    refine ⟨q,?_⟩
    rw [binary a n p q old,e]
    by_cases t : m ≤ 2^n
    · simp [v,q,t,Nat.not_lt_of_ge t]
    have large := Nat.lt_of_not_ge t
    simp [v,q,t,large] <;> omega

/-- The controller can preselect any desired numerator using just
    the start time. Keeping only that clock does not prevent fitting. -/
theorem enough (a : Fin 2) (m : Nat) :
    (∃ p, count a 16 p=m) ↔ m≤65536 := range _ _ _

end OneClock

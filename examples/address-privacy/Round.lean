import Reading

/- Arrange a linear schedule around a circle. If both ends are the
   same label, find two consecutive labels different from that end.
   Reversing the suffix across this cut makes the ends distinct. -/
namespace Round
open Turns Counts
variable {k n : Nat}

def loop (s : Nat → Fin k) (n : Nat) :=
  legal s n ∧ (0<n → s (n-1) ≠ s 0)

theorem dense {s : Nat → Fin k} {a : Fin k} (p : s 0=a)
    (hit : ∀ i, i+1<n → s i=a ∨ s (i+1)=a)
    (pos : 0<n) : n + unit (s (n-1)) a ≤ 2 * uses s n a := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [uses,unit,p]
    | succ n ih =>
      have u := ih (fun i h => hit i (by omega)) (by omega)
      have w := hit n (by omega)
      simp only [Nat.add_sub_cancel,unit] at u
      rw [uses]
      change n+1+1 + unit (s ((n+1+1)-1)) a ≤
        2 * (uses s (n+1) a + unit (s (n+1)) a)
      simp only [Nat.add_sub_cancel,unit]
      split <;> split at u <;> omega

theorem gap {s : Nat → Fin k} (pos : 0<n) (e : s (n-1)=s 0)
    (max : ∀ a, 2*uses s n a ≤ n) :
    ∃ i, i+1<n ∧ s i ≠ s 0 ∧ s (i+1) ≠ s 0 := by
  apply Classical.byContradiction
  intro no
  have hit : ∀ i, i+1<n → s i=s 0 ∨ s (i+1)=s 0 := by
    intro i p
    by_cases h : s i=s 0
    · exact Or.inl h
    exact Or.inr (Classical.byContradiction (fun q => no ⟨i,p,h,q⟩))
  have h := dense rfl hit pos
  have v := max (s 0)
  rw [e] at h
  simp [unit] at h
  omega

theorem segment (s : Nat → Fin k) (b r : Nat) (a : Fin k) :
    uses s (b+r) a = uses s b a + uses (fun t => s (b+t)) r a := by
  induction r with
  | zero => simp [uses]
  | succ r ih =>
    rw [← Nat.add_assoc,uses]
    change uses s (b+r) a + unit (s (b+r)) a =
      uses s b a + uses (fun t => s (b+t)) (r+1) a
    conv => rhs; rw [uses]
    simp only [ih,Nat.add_assoc]

def flip (s : Nat → Fin k) (n b i : Nat) :=
  if i<b then s i else s (b+(n-1-i))

theorem keeps (s : Nat → Fin k) {b : Nat} (le : b≤n) :
    uses (flip s n b) n = uses s n := by
  have l : ∀ i, i<b → flip s n b i=s i := fun i p => ite_eq_left p
  have r : ∀ t, t<n-b → flip s n b (b+t) = ReversePlan.rev (fun j => s (b+j)) (n-b) t := by
    intro t h
    rw [flip,ite_eq_right (by omega),ReversePlan.rev]
    rw [show n-1-(b+t)=n-b-1-t by omega]
  funext a
  have old := segment s b (n-b) a
  have new := segment (flip s n b) b (n-b) a
  rw [Nat.add_sub_of_le le] at old new
  have u := congrFun (Turns.agree (s:=fun t => flip s n b (b+t)) r) a
  rw [ReversePlan.same] at u
  rw [new,old,Turns.agree l,u]

theorem circular {s : Nat → Fin k} (ok : legal s n) (max : ∀ a, 2*uses s n a ≤ n) :
    ∃ v, loop v n ∧ uses v n=uses s n := by
  by_cases good : 0<n → s (n-1) ≠ s 0
  · exact ⟨s,⟨ok,good⟩,rfl⟩
  have pos : 0<n := Nat.lt_of_not_ge (fun h => good (fun p => by omega))
  have same : s (n-1)=s 0 := Classical.byContradiction (fun q => good (fun _ => q))
  obtain ⟨i,p,j,u⟩ := gap pos same max
  refine ⟨flip s n (i+1),⟨?_,?_⟩,keeps s (by omega)⟩
  · intro t h
    by_cases e : t<i
    · rw [flip,flip,ite_eq_left (by omega),ite_eq_left (by omega)]
      exact ok t h
    by_cases eq : t=i
    · subst t
      rw [flip,flip,ite_eq_left (by omega),ite_eq_right (by omega),
        Nat.add_sub_of_le (show i+1≤n-1 by omega),same]
      exact j
    rw [flip,flip,ite_eq_right (by omega),ite_eq_right (by omega)]
    have w := ok (i+1+(n-1-(t+1))) (by omega)
    rw [show i+1+(n-1-(t+1))+1=i+1+(n-1-t) by omega] at w
    exact w.symm
  · intro _
    simp [flip,show ¬ n-1<i+1 by omega,u]

end Round

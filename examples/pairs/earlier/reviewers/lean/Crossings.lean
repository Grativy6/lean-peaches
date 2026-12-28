import Normalize
namespace Repair
variable {n i j : Nat} {s : Stock} {x : Bool}
def seated (n : Nat) (s : Stock) := ∃ w, Walk n true s w
def oneOrMore (n : Nat) (s : Stock) := ∃ j<n, ∃ u, s j u=true
def covers (n : Nat) (s : Stock) (i : Nat) (x : Bool) :=
  ∃ j<n, (i<j ∧ s j x=true) ∨ (j<i ∧ s j (!x)=true)
def bothWays (n : Nat) (s : Stock) := ∀ i < n, ∀ x, covers n s i x

/-- A walk from one value to the other must spend a permission
somewhere, leaving the starting value on that edge. -/
theorem exit_at {w : Bits} {a b : Nat}
    (h : ∀ i<n, lets s i (w i) (w (i+1)))
    (l : a≤b) (r : b≤n) (d : w a ≠ w b) : ∃ i, a≤i ∧ i<b ∧ s i (w a)=true := by
  induction b with
  | zero => have : a=0 := by omega
            exact (d (congrArg w this)).elim
  | succ b ih =>
    have v : a≤b := by
      by_cases t : a=b+1
      · exact (d (congrArg w t)).elim
      omega
    by_cases eq : w a=w b
    · have z := (h b r).resolve_left (fun e => d (eq.trans e.symm))
      exact ⟨b,v,by omega,eq.symm ▸ z⟩
    · obtain ⟨i,left,right,t⟩ := ih v (by omega) eq
      exact ⟨i,left,by omega,t⟩

def jump (j : Nat) (x : Bool) : Bits := fun i => if i≤j then x else !x
theorem single (l : j<n) (e : s j x=true) : Walk n true s (jump j x) := by
  constructor
  · simp [jump,show ¬n≤j by omega]
  · intro i h
    unfold lets jump
    by_cases d : i=j
    · subst i; simp [e]
    left
    split <;> split <;> first | rfl | omega

theorem start_iff (n : Nat) (s : Stock) : seated n s ↔ oneOrMore n s := by
  constructor
  · rintro ⟨w,g,t⟩
    obtain ⟨i,_,l,e⟩ := exit_at t (Nat.zero_le n) (Nat.le_refl _)
      (by rw [g];cases w 0 <;> decide)
    exact ⟨i,l,w 0,e⟩
  · rintro ⟨i,l,x,e⟩
    exact ⟨_,single l e⟩

theorem old_iff (l : i<n) :
    (∃ w, Walk n true s w ∧ w i=x ∧ w (i+1)=x) ↔ covers n s i x := by
  constructor
  · rintro ⟨w,⟨g,t⟩,u,v⟩
    by_cases e : w 0=x
    · have z : w (i+1) ≠ w n := by rw [g,v,e];cases x <;> decide
      obtain ⟨j,left,right,h⟩ := exit_at t l (Nat.le_refl n) z
      exact ⟨j,right,Or.inl ⟨left,v ▸ h⟩⟩
    · obtain ⟨j,left,right,h⟩ := exit_at t (Nat.zero_le i) (Nat.le_of_lt l) (by rwa [u])
      have d : w 0 = !x := by cases x <;> cases y : w 0 <;> simp_all
      exact ⟨j,by omega,Or.inr ⟨right,d ▸ h⟩⟩
  · rintro ⟨j,jl,⟨r,e⟩|⟨r,e⟩⟩
    · exact ⟨_,single jl e,by simp [jump,Nat.le_of_lt r],by simp [jump,show i+1≤j from r]⟩
    · exact ⟨_,single jl e,by simp [jump,show ¬i≤j by omega],by simp [jump,show ¬i+1≤j by omega]⟩

theorem full_iff (n : Nat) (s : Stock) : full n true s ↔ bothWays n s := by
  constructor
  · intro h i l u
    exact (old_iff l).mp (h i l u u (Or.inl rfl))
  · intro h i l u v ok
    by_cases e : v=u
    · subst v;exact (old_iff l).mpr (h _ l u)
    have add := ok.resolve_left e
    have opposite : (!u)=v := by cases v <;> cases u <;> simp_all
    exact ⟨_,single l add,by simp [jump],by simp [jump,opposite,show ¬i+1≤i by omega]⟩
end Repair

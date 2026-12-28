import Columns
namespace Columns

def slots (N k : Nat) := N+1-2*k
def groups (p : Press) (q N : Nat) := 1+marks (combine p q) 0 N
def bound (d r k q : Nat) := 1 + (d * min k q + min r q)
def reach (N k q t : Nat) := ∃ p, valid N k q p ∧ t ≤ groups p q N

theorem one {f : Line} {N k : Nat} (h : legal N k f)
    (a n : Nat) (w : n ≤ k) : marks f a n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [marks]
    split
    next yes =>
      have z : marks f a n = 0 := by
        apply (none_iff _ _ _).mpr
        intro i ai lt t
        have := h.2 i _ lt t yes
        omega
      omega
    next => exact Nat.add_zero _ ▸ ih (by omega)

theorem subadd (p : Press) (q a n : Nat) :
    marks (combine p (q+1)) a n ≤ marks (combine p q) a n + marks (p q) a n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [marks, marks, marks]
    rw [show combine p (q+1) (a+n) = (combine p q (a+n) || p q (a+n)) from rfl]
    cases combine p q (a+n) <;> cases p q (a+n) <;> simp <;> omega

theorem block {N k q : Nat} {p : Press} (h : valid N k q p)
    (a n : Nat) (w : n ≤ k) : marks (combine p q) a n ≤ min n q := by
  refine Nat.le_min.mpr ⟨short _ _ _,?_⟩
  induction q with
  | zero => exact Nat.le_of_eq ((none_iff _ _ _).mpr (by simp [combine]))
  | succ q ih =>
    have prev := ih (fun i e => h i (by omega))
    have last := one (h q (by omega)) a n w
    have := subadd p q a n
    omega

theorem compress {N k : Nat} {f : Line} (h : ∀ i, f i = true → k ≤ i ∧ i+k ≤ N)
    (pos : 0 < k) (kn : k ≤ N) : marks f 0 N = marks f k (slots N k) := by
  let m := slots N k
  have L : k+m ≤ N := by unfold m slots;omega
  have left : marks f 0 k = 0 := (none_iff _ _ _).mpr (by
    intro i _ b hi
    have := h i hi
    omega)
  have right : marks f (k+m) (N-(k+m)) = 0 := (none_iff _ _ _).mpr (by
    intro i e _ hi
    have := h i hi
    unfold m slots at e
    omega)
  have u := cat f 0 (k+m) (N-(k+m))
  rw [Nat.zero_add, Nat.add_sub_of_le L,right,Nat.add_zero, cat,left,Nat.zero_add,Nat.zero_add] at u
  exact u

theorem frame {N k q : Nat} {p : Press} (h : valid N k q p) (i : Nat)
    (t : combine p q i = true) : k ≤ i ∧ i+k ≤ N := by
  obtain ⟨j,l,hj⟩ := (appeared _ _ _).mp t
  exact (h j l).1 _ hj

theorem cap {N k q : Nat} {p : Press} (h : valid N k q p) (d r : Nat)
    (w : r ≤ k) : marks (combine p q) k (d*k+r) ≤ d * min k q + min r q := by
  have full (d : Nat) : marks (combine p q) k (d*k) ≤ d * min k q := by
    induction d with
    | zero => simp [marks]
    | succ d ih =>
      rw [Nat.succ_mul,cat,Nat.succ_mul]
      exact Nat.add_le_add ih (block h _ k (Nat.le_refl _))
  rw [cat]
  exact Nat.add_le_add (full d) (block h _ r w)

/-- A rank names a real transcript class. No holes and no extra ranks. -/
theorem realized {f : Line} {N : Nat} (pos : 0 < N) (zero : f 0 ≠ true) (z : Nat) :
    (∃ x < N, label f x = z) ↔ z ≤ marks f 0 N := by
  constructor
  · rintro ⟨x,l,rfl⟩
    have e := cat f 0 (x+1) (N-(x+1))
    rw [Nat.add_sub_of_le l] at e
    unfold label
    omega
  · induction N with
    | zero => omega
    | succ n ih =>
      intro le
      by_cases e : z = marks f 0 (n+1)
      · exact ⟨n,by omega,e.symm⟩
      rw [marks] at le e
      have nz : 0 < n := by
        by_cases t : n=0
        · subst n
          simp [marks,zero] at le e
          omega
        omega
      obtain ⟨x,hx,e⟩ := ih nz (by split at le <;> split at e <;> omega)
      exact ⟨x,by omega,e⟩

theorem ranks {N k q : Nat} {p : Press} (pos : 0 < k) (kn : k ≤ N)
    (h : valid N k q p) (z : Nat) :
    (∃ x < N, label (combine p q) x = z) ↔ z < groups p q N := by
  have z0 : combine p q 0 ≠ true := fun c => Nat.not_le.mpr pos (frame h _ c).1
  rw [realized (by omega : 0 < N) z0]
  unfold groups
  omega
end Columns

import Std
namespace Columns
abbrev Line := Nat → Bool
abbrev Press := Nat → Line
abbrev Head := Nat → Nat

/-- f j means that the headline changes just before ledger j. -/
def marks (f : Line) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => marks f a n + if f (a+n) then 1 else 0

def label (f : Line) (t : Nat) := marks f 0 (t+1)
def quiet (N k : Nat) (v : Head) :=
  ∀ x < N, ∃ a, a ≤ x ∧ x < a+k ∧ a+k ≤ N ∧ ∀ y, a ≤ y → y < a+k → v x = v y

def internal (N : Nat) (f : Line) := ∀ i, f i = true → 0 < i ∧ i < N
def legal (N k : Nat) (f : Line) :=
  (∀ i, f i = true → k ≤ i ∧ i+k ≤ N) ∧
  ∀ i j, i < j → f i = true → f j = true → i+k ≤ j

def combine (p : Press) : Nat → Line
  | 0 => fun _ => false
  | q+1 => fun i => combine p q i || p q i
def valid (N k q : Nat) (p : Press) := ∀ j < q, legal N k (p j)
def indist (p : Press) (q x y : Nat) := ∀ j < q, label (p j) x = label (p j) y

theorem cat (f : Line) (a m n : Nat) :
    marks f a (m+n) = marks f a m + marks f (a+m) n := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    rw [← Nat.add_assoc,marks,ih,marks,Nat.add_assoc a m n]
    omega

theorem short (f : Line) (a n : Nat) : marks f a n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [marks]; split <;> omega

theorem none_iff (f : Line) (a n : Nat) :
    marks f a n = 0 ↔ ∀ i, a ≤ i → i < a+n → f i ≠ true := by
  induction n with
  | zero => exact ⟨fun _ => by omega,fun _ => rfl⟩
  | succ n ih =>
    rw [marks]
    constructor
    · intro h i l r
      by_cases e : i = a+n
      · subst i; intro y; simp [y] at h
      · exact ih.mp (by omega) i l (by omega)
    · intro h
      have no := h (a+n) (by omega) (by omega)
      have pre := ih.mpr (fun i l r => h i l (by omega))
      simp [pre,no]

theorem separate {x y : Nat} (f : Line) (lt : x ≤ y) :
    label f x = label f y ↔ ∀ i, x < i → i ≤ y → f i ≠ true := by
  have sum := cat f 0 (x+1) (y-x)
  rw [Nat.zero_add,show x+1+(y-x)=y+1 by omega] at sum
  unfold label
  rw [sum]
  have h := none_iff f (x+1) (y-x)
  exact ⟨fun p i l r => h.mp (by omega) i l (by omega),
    fun f0 => by have := h.mpr (fun i l r => f0 i l (by omega)); omega⟩

theorem appeared (p : Press) (q i : Nat) :
    combine p q i = true ↔ ∃ j < q, p j i = true := by
  induction q with
  | zero => simp [combine]
  | succ q ih =>
    rw [combine,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,l,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨q,by omega,h⟩
    · rintro ⟨j,l,h⟩
      by_cases e : j=q
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨j,by omega,h⟩

theorem joined (p : Press) (q x y : Nat) :
    label (combine p q) x = label (combine p q) y ↔ indist p q x y := by
  have dir : ∀ u v, u ≤ v → (label (combine p q) u = label (combine p q) v ↔ indist p q u v) := by
    intro u v h
    rw [separate _ h]
    constructor
    · intro e j l
      exact (separate _ h).mpr fun i a b c => e i a b ((appeared p q i).mpr ⟨j,l,c⟩)
    · intro e i a b c
      obtain ⟨j,l,d⟩ := (appeared p q i).mp c
      exact (separate _ h).mp (e j l) i a b d
  rcases Nat.le_total x y with l|l
  · exact dir x y l
  · exact ⟨fun h j w => ((dir y x l).mp h.symm j w).symm,
           fun h => ((dir y x l).mpr (fun j w => (h j w).symm)).symm⟩

/-- Choose the previous cut, taking zero when no cut has been met. -/
theorem previous (f : Line) (x : Nat) :
    ∃ a, a ≤ x ∧ (a = 0 ∨ f a = true) ∧ ∀ i, a < i → i ≤ x → f i ≠ true := by
  induction x with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl,by omega⟩
  | succ x ih =>
    by_cases c : f (x+1) = true
    · exact ⟨x+1,Nat.le_refl _,Or.inr c,by omega⟩
    obtain ⟨a,l,r,h⟩ := ih
    refine ⟨a,by omega,r,?_⟩
    intro i ai ix
    by_cases e : i=x+1
    · exact e.symm ▸ c
    exact h i ai (by omega)

theorem quiet_of {N k : Nat} {f : Line} (pos : 0 < k) (enough : k ≤ N)
    (safe : legal N k f) : quiet N k (label f) := by
  intro x hx
  obtain ⟨a,ax,c,e⟩ := previous f x
  have bound : a+k ≤ N := c.elim (by omega) (fun t => (safe.1 _ t).2)
  let b := max a (x+1-k)
  have far : ∀ i, a < i → f i = true → a+k ≤ i := by
    intro i ai t
    rcases c with rfl|ca
    · simpa using (safe.1 _ t).1
    exact safe.2 a i ai ca t
  have constant : ∀ y, b ≤ y → y < b+k → label f a = label f y := by
    intro y by' yk
    refine (separate _ (by unfold b at *; omega : a ≤ y)).mpr ?_
    intro i ai iy hit
    have := far i ai hit
    apply e i ai _ hit
    unfold b at *
    omega
  have bx : b ≤ x := by unfold b; omega
  have xb : x < b+k := by unfold b; omega
  exact ⟨b,bx,xb,by unfold b; omega,fun y lo hi =>
    (constant x bx xb).symm.trans (constant y lo hi)⟩

theorem margins {N k : Nat} {f : Line} (h : quiet N k (label f))
    {x : Nat} (l : x < N) : ∃ a, a ≤ x ∧ x < a+k ∧ a+k ≤ N ∧
      ∀ i, a < i → i < a+k → f i ≠ true := by
  obtain ⟨a,le,lt,c,eq⟩ := h x l
  refine ⟨a,le,lt,c,?_⟩
  intro i ai ik
  have same := (eq a (by omega) (by omega)).symm.trans (eq i (by omega) ik)
  exact (separate f (by omega : a ≤ i)).mp same i ai (Nat.le_refl _)

theorem legal_of {N k : Nat} {f : Line} (h : quiet N k (label f))
    (inside : internal N f) : legal N k f := by
  have right : ∀ i, f i = true → i+k ≤ N ∧ ∀ j, i < j → f j = true → i+k ≤ j := by
    intro i hi
    obtain ⟨a,ai,ik,b,e⟩ := margins h (inside i hi).2
    have eq : i = a := by
      apply Decidable.byContradiction
      intro bad
      exact e i (by omega) ik hi
    subst a
    exact ⟨b,fun j ij hj => Nat.le_of_not_gt (fun l => e j ij l hj)⟩
  refine ⟨?_,fun i j ij hi => (right i hi).2 j ij⟩
  intro i hi
  have bd := inside i hi
  obtain ⟨a,le,lt,b,e⟩ := margins h (show i-1 < N by omega)
  exact ⟨Nat.le_of_not_gt (fun ik => e i (by omega) (by omega) hi),(right i hi).1⟩
end Columns

import ThreeCovers
namespace Clues
open TwoCovers ThreeCovers
abbrev Count := Nat → Nat
abbrev Album := Nat → Mask
def sum (n : Nat) (g : Count) := accumulate n g
def mark (a j : Nat) := if j=a then 1 else 0
def entries (p : Mask) : Count := fun j => asN (p j)

theorem add (n : Nat) (g : Count) : sum (n+1) g=sum n g + g n := rfl
theorem count_step (n : Nat) (p : Mask) : Width (n+1) p=Width n p + asN (p n) := rfl
theorem sum_add (n : Nat) (f g : Count) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add,add,add,ih];omega

theorem const (n c : Nat) : sum n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sum,accumulate,Covers.tickets]
  | succ n ih => rw [add,ih,Nat.succ_mul]

theorem flip_sum (n d : Nat) (g : Nat → Count) :
    sum n (fun j => sum d (fun i => g i j)) = sum d (fun i => sum n (g i)) := by
  induction d with
  | zero => change sum n (fun _ => 0)=0;simpa using const n 0
  | succ d ih =>
    simp only [add,sum_add,ih]

variable {n i a : Nat} {f g : Count}
theorem le (h : ∀ i<n, f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [add,add];exact Nat.add_le_add (ih fun j l => h j (by omega)) (h n (by omega))

theorem equal (h : ∀ i<n, f i = g i) : sum n f = sum n g :=
  Nat.le_antisymm (le fun i I => Nat.le_of_eq (h i I)) (le fun i I => Nat.le_of_eq (h i I).symm)

theorem at_mark (n a : Nat) : sum n (mark a) = if a<n then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add,ih]
    unfold mark
    split <;> split <;> split <;> omega

theorem tight (h : ∀ j<n, f j ≤ g j) (e : sum n g ≤ sum n f)
    (i : Nat) (I : i<n) : f i = g i := by
  by_cases l : f i = g i
  · exact l
  have extra : sum n (fun j => f j + mark i j) ≤ sum n g := by
    apply le
    intro j J
    have := h j J
    unfold mark
    split
    · subst j;omega
    omega
  rw [sum_add,at_mark,ite_eq_left I] at extra
  omega

theorem lower {c : Nat} (h : ∀ i<n, c ≤ g i) : n*c ≤ sum n g :=
  (const n c) ▸ le (f:=fun _ => c) h

theorem upper {c : Nat} (h : ∀ i<n, g i ≤ c) : sum n g ≤ n*c :=
  (const n c) ▸ le (g:=fun _ => c) h

theorem single {k : Nat} (h : ∀ i<n, g i ≤ 1)
    (u : ∀ i j, i<n → j<n → 0<g i → 0<g j → i=j) (bound : ∀ i<n, g i ≤ k) :
    sum n g ≤ k := by
  by_cases existsI : ∃ i<n, 0<g i
  · obtain ⟨i,I,m⟩ := existsI
    have z := bound i I
    have c : sum n g ≤ sum n (mark i) := by
      apply le
      intro j J
      have := h j J
      have := u i j I J m
      unfold mark
      split <;> omega
    rw [at_mark] at c
    split at c <;> omega
  · have c : sum n g ≤ n*0 := upper fun i I => Nat.le_of_not_gt fun m => existsI ⟨i,I,m⟩
    omega

theorem width_prefix (m a : Nat) :
    Width m (fun j => decide (j≤a))=min m (a+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [count_step,ih]
    unfold asN
    simp only [decide_eq_true_eq]
    split <;> omega
end Clues

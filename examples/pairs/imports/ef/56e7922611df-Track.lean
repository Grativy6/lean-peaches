import Direction

/- Room A. Number joins from 1. Position 0 is a sentinel and
   each actual label is interpreted by the same periodic reader. -/
namespace Track

abbrev Plan := Nat → Nat
def tag (s : Plan) (i : Nat) := if i=0 then 0 else s i%17
def plan (s : Plan) (j : Nat) : Fin 17 := ⟨s (j+1)%17,Nat.mod_lt _ (by decide)⟩
def valid (s : Plan) := ∀ i j, i<j → j≤16 → tag s i≠tag s j
def legal (s : Plan) := ∀ i, 1≤i → i<16 → tag s i≠tag s (i+1)
def accepts (s : Plan) (N : Nat) := Direction.accepts (by decide) (plan s) 16 N
def start (s : Plan) (i : Nat) := Shared.start (plan s) i
def price (s : Plan) := start s 16+17
def high (s : Plan) := 512<price s
def mark (s : Plan) (i : Nat) := 34*i-start s i

theorem allowed {s : Plan} (h : valid s) : legal s :=
  fun i _ l => h _ _ (by omega) (by omega)

theorem realPlan {s : Plan} (l : legal s) : Turns.legal (plan s) 16 := by
  intro i h e
  have v := l (i+1) (by omega) h
  apply v
  simp only [tag,Nat.add_one_ne_zero,ite_false]
  exact congrArg Fin.val e

theorem optimum (s : Plan) (N : Nat) (l : legal s) : accepts s N ↔ price s≤N :=
  Direction.price_of _ (realPlan l) N

theorem gap (s : Plan) (i : Nat) :
    start s i+16 ≤ start s (i+1) ∧ start s (i+1) ≤ start s i+32 := by
  have h := Shared.interval (start s i+16) (plan s i)
  change start s i+16 ≤ Shared.align (start s i+16) (plan s i) ∧ _ at h
  change start s i+16 ≤ Shared.align (start s i+16) (plan s i) ∧
    Shared.align (start s i+16) (plan s i) ≤ start s i+32
  omega

theorem label (s : Plan) (i : Nat) : start s i%17 = tag s i := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := congrArg Fin.val (Shared.tag_at (by decide : 0<17) (start s i+16) (plan s i))
    simp only [tag,Nat.succ_ne_zero,ite_false]
    exact h

theorem dist (s : Plan) (i j : Nat) (l : i≤j) :
    start s i+16*j ≤ start s j+16*i ∧ start s j+32*i ≤ start s i+32*j := by
  induction l with
  | refl => omega
  | @step n h ih =>
    rw [Nat.succ_eq_add_one]
    have a := gap s n
    omega

theorem limits (s : Plan) (i : Nat) : 16*i ≤ start s i ∧ start s i ≤ 32*i := by
  have h := dist s 0 i (Nat.zero_le _)
  rw [show start s 0=0 by rfl] at h
  omega

theorem bounds (s : Plan) : 273 ≤ price s ∧ price s ≤ 529 := by
  have h := limits s 16
  unfold price
  omega

theorem marked (s : Plan) (i : Nat) : mark s i+start s i=34*i := by
  have h := limits s i
  unfold mark
  omega

theorem link (s v : Plan) (i j : Nat) : mark s i%17=mark v j%17 ↔ tag s i=tag v j := by
  rw [←label,←label]
  have l := marked s i
  have r := marked v j
  omega

theorem recover (s : Plan) (i : Nat) : (17-mark s i%17)%17=tag s i := by
  rw [←label]
  have l := marked s i
  omega

def neighbor (t : Nat) := 1≤t ∧ t<16
def move (t i : Nat) := if i=t then t+1 else if i=t+1 then t else i
def swap (s : Plan) (t i : Nat) := s (move t i)
def paired (s v : Plan) (t : Nat) :=
  tag s t=tag v (t+1) ∧ tag s (t+1)=tag v t ∧ ∀ i, i≤16 → i≠t → i≠t+1 → tag s i=tag v i
def same (s v : Plan) := ∀ i, i≤16 → tag s i=tag v i

theorem move_twice (t i : Nat) : move t (move t i)=i := by
  unfold move
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem swapped (s : Plan) (t i : Nat) (T : neighbor t) : tag (swap s t) i=tag s (move t i) := by
  have eq : i=0 ↔ move t i=0 := by unfold neighbor at T;unfold move;split <;> (try split) <;> omega
  unfold tag swap
  simp only [eq]

theorem exchange (s : Plan) (t : Nat) (T : neighbor t) : paired s (swap s t) t := by
  unfold paired
  rw [swapped _ _ _ T,swapped _ _ _ T]
  refine ⟨by simp [move],by simp [move],?_⟩
  intro i _ a b
  rw [swapped _ _ _ T,move,ite_eq_right a,ite_eq_right b]

theorem reversed {s v : Plan} {t : Nat} (h : paired s v t) : paired v s t :=
  ⟨h.2.1.symm,h.1.symm,fun i l a b => (h.2.2 i l a b).symm⟩

theorem preserved {s : Plan} {t : Nat} (T : neighbor t) (H : valid s) : valid (swap s t) := by
  have lim (i : Nat) (l : i≤16) : move t i≤16 := by
    unfold neighbor at T
    unfold move
    split <;> (try split) <;> omega
  intro i j l r
  rw [swapped _ _ _ T,swapped _ _ _ T]
  have ne : move t i≠move t j := by
    intro e
    have z := congrArg (move t) e
    rw [move_twice,move_twice] at z
    omega
  rcases Nat.lt_or_ge (move t i) (move t j) with a|a
  · exact H _ _ a (lim _ r)
  · exact Ne.symm (H _ _ (by omega) (lim _ (by omega)))

end Track

import Std

/-!
# Two neighboring replies

A feed f records the total benefit from reading its first t replies.
At t = 0 the user is still outside. Reply index i is zero-based.
Swapping i and i+1 can affect only the stop after i+1 replies.
-/
namespace OneMore.Swap

abbrev Feed := Nat → Int

def gain (f : Feed) (i : Nat) : Int := f (i+1) - f i

def Valid (f : Feed) : Prop := f 0 = 0 ∧ ∀ i, f i ≤ f (i+1)

def net (c : Nat) (f : Feed) (t : Nat) : Int := f t - (c : Int) * (t : Int)

def Best (u : Feed) (a : Nat) : Prop := ∀ t, t ≠ a → u t < u a

/-- At t choose any k more replies, including zero. Subtract the past. -/
def plan (u : Feed) (t k : Nat) : Int := u (t+k) - u t

def swap (f : Feed) (i t : Nat) : Int :=
  if t = i+1 then f i + gain f (i+1) else f t

variable {f u v : Feed} {a b c i t : Nat}

theorem still_best (h : Best u a) (ht : t ≤ a) : Best (plan u t) (a-t) := by
  intro j hj
  have s := h (t+j) (by omega)
  unfold plan
  rw [show t + (a - t) = a by omega]
  omega

theorem stay_by_choice (h : Best u a) (ht : t < a) :
    0 < plan u t (a-t) ∧ Best (plan u t) (a-t) := by
  have s := still_best h (Nat.le_of_lt ht)
  have z := s 0 (by omega)
  exact ⟨by simpa [plan] using z, s⟩

theorem exit_by_choice (h : Best u a) : Best (plan u a) 0 := by
  simpa using still_best h (Nat.le_refl a)

/-- Any strict loss requires worsening the old stopping option. -/
theorem lost_option (h : Best v b) (loss : v b < u a) : v a < u a := by
  by_cases eq : a = b
  · subst b; exact loss
  · exact Int.lt_trans (h a eq) loss

theorem unchanged (h : t ≠ i+1) : swap f i t = f t := ite_eq_right h

theorem unchanged_net (h : t ≠ i+1) : net c (swap f i) t = net c f t := by
  rw [net, unchanged h, net]

theorem moved_down (f : Feed) (i : Nat) :
    gain (swap f i) (i+1) = gain f i := by
  simp [gain, swap]
  omega

theorem moved_up (f : Feed) (i : Nat) :
    gain (swap f i) i = gain f (i+1) := by
  simp [gain, swap]
  omega

theorem same_replies (hi : t ≠ i) (hj : t ≠ i+1) :
    gain (swap f i) t = gain f t := by
  unfold gain
  rw [unchanged hj, unchanged (show t+1 ≠ i+1 by omega)]

theorem valid_swap (h : Valid f) (i : Nat) : Valid (swap f i) := by
  refine ⟨by simp [swap, h.1], ?_⟩
  intro t
  suffices 0 ≤ gain (swap f i) t by unfold gain at this; omega
  have good : ∀ j, 0 ≤ gain f j := by
    intro j
    have := h.2 j
    unfold gain
    omega
  by_cases ht : t = i
  · rw [ht, moved_up]; apply good
  by_cases hu : t = i+1
  · rw [hu, moved_down]; apply good
  rw [same_replies ht hu]
  apply good

theorem adjustment (c : Nat) (f : Feed) (i : Nat) :
    net c (swap f i) (i+1) = net c f (i+1) - (gain f i - gain f (i+1)) := by
  simp [net, swap, gain]
  omega

/-- With different strict stops, one of them must separate the two replies.
Which one it is decides who gained, even without the values. -/
theorem direction (old : Best (net c f) a) (new : Best (net c (swap f i)) b)
    (diff : a ≠ b) :
    (a = i+1 ∧ net c (swap f i) b < net c f a) ∨
    (b = i+1 ∧ net c f a < net c (swap f i) b) := by
  by_cases atOld : a = i+1
  · left
    refine ⟨atOld, ?_⟩
    rw [unchanged_net (show b ≠ i+1 by omega)]
    exact old b diff.symm
  · have h := new a diff
    rw [unchanged_net atOld] at h
    refine Or.inr ⟨?_, h⟩
    by_cases hb : b = i+1
    · exact hb
    rw [unchanged_net hb] at h
    exact False.elim ((Int.lt_irrefl _) (Int.lt_trans h (old b diff.symm)))

theorem loss_iff (old : Best (net c f) a) (new : Best (net c (swap f i)) b)
    (diff : a ≠ b) :
    net c (swap f i) b < net c f a ↔ a = i+1 := by
  rcases direction old new diff with h | h <;> omega

theorem improvement_iff (old : Best (net c f) a) (new : Best (net c (swap f i)) b)
    (diff : a ≠ b) :
    net c f a < net c (swap f i) b ↔ b = i+1 := by
  rcases direction old new diff with h | h <;> omega

def RunnerUp (u : Feed) (a b : Nat) : Prop :=
  b ≠ a ∧ ∀ t, t ≠ a → t ≠ b → u t < u b

/-- The loss at the old stop must exceed the lead over the runner-up.
At equality, strict choice is lost. -/
theorem switch_iff (c : Nat) (f : Feed) (i b : Nat) :
    (b ≠ i+1 ∧ Best (net c (swap f i)) b) ↔
    (RunnerUp (net c f) (i+1) b ∧
     net c f (i+1) - net c f b < gain f i - gain f (i+1)) := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨⟨hb, ?_⟩, ?_⟩
    · intro j hj hne
      have k := h j hne
      rwa [unchanged_net hj, unchanged_net hb] at k
    · have k := h (i+1) hb.symm
      rw [adjustment, unchanged_net hb] at k
      omega
  · rintro ⟨⟨hb, best⟩, h⟩
    refine ⟨hb, ?_⟩
    intro j hj
    rw [unchanged_net hb]
    by_cases eq : j = i+1
    · rw [eq, adjustment]; omega
    rw [unchanged_net eq]
    exact best j eq hj

end OneMore.Swap

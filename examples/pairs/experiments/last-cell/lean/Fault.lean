/- A query is one bit of a hidden input, with either orientation.
   A pool specifies which inputs can still absorb how many further errors. -/
import Std

namespace Fault
abbrev View := Nat → Bool
abbrev Panel := Nat → View
abbrev Label := Nat → Nat
abbrev Pool := Nat → Nat → Prop
def diff (x y : Bool) : Nat := if x = y then 0 else 1
def inv (x : View) : View := fun u => !(x u)
def legal (g : Panel) (x : View) : Prop := ∃ i, x = g i ∨ x = inv (g i)
def see (p : Pool) (q : View) (b : Bool) : Pool :=
  fun s k => p s (k + diff (q s) b)
def Win (g : Panel) (f : Label) : Nat → Pool → Prop
  | 0, p => ∀ s u, p s 0 → p u 0 → f s = f u
  | n+1, p => ∃ q, legal g q ∧ ∀ b, Win g f n (see p q b)
def start (D : Nat → Prop) (t : Nat) : Pool := fun x k => D x ∧ k ≤ t

theorem mirror {g : Panel} {x : View} (h : legal g x) : legal g (inv x) := by
  obtain ⟨i, rfl|rfl⟩ := h
  · exact ⟨i, Or.inr rfl⟩
  · exact ⟨i, Or.inl (by funext s; simp [inv])⟩

variable {g : Panel} {f : Label}

theorem stop (n : Nat) (p : Pool)
    (same : ∀ x y a b, p x a → p y b → f x = f y) : Win g f n p := by
  induction n generalizing p with
  | zero => exact fun x y => same x y 0 0
  | succ n ih =>
    refine ⟨g 0, ⟨0, Or.inl rfl⟩, fun b => ih _ ?_⟩
    exact fun x y _ _ h k => same x y _ _ h k

-- Pay p x t i says the initial budget t has been charged i times on this prefix.
def Pay (p : Pool) (x t i : Nat) := ∀ k, k+i ≤ t → p x k
theorem advance {p : Pool} {x t i : Nat} (h : Pay p x t i) (q : View) (b : Bool) :
    Pay (see p q b) x t (i+diff (q x) b) := by
  intro k hk
  apply h
  omega

theorem truthful {p : Pool} {x t : Nat} (h : Pay p x t 0) (q : View) :
    Pay (see p q (q x)) x t 0 := by
  simpa [diff] using advance h q (q x)

theorem suffix {n : Nat} {p : Pool} {x y : Nat}
    (w : Win g f n p) (hx : Pay p x n 0) (hy : p y 0) : f x = f y := by
  induction n generalizing p with
  | zero => exact w x y (hx 0 (by decide)) hy
  | succ n ih =>
    obtain ⟨q, _, children⟩ := w
    apply ih (children (q y))
    · intro k hk
      apply hx
      unfold diff
      split <;> omega
    · simpa [see, diff] using hy

structure Fan (g : Panel) (f : Label) where
  x : Nat
  a : Nat
  b : Nat
  c : Nat
  neqA : f x ≠ f a
  neqB : f x ≠ f b
  narrow : ∀ q, legal g q →
    diff (q a) (q x) + diff (q b) (q x) + diff (q c) (q x) ≤ 1

def spend (s : Fan g f) (q : View) :=
  diff (q s.a) (q s.x) + diff (q s.b) (q s.x) + diff (q s.c) (q s.x)

-- If the third spoke is absent its charge starts at t+1.
structure Account (s : Fan g f) (t : Nat) (p : Pool) (z : Nat) : Prop where
  centre : Pay p s.x t 0
  bills : ∃ i j k, Pay p s.a t i ∧ Pay p s.b t j ∧ Pay p s.c t k ∧
    (f s.x ≠ f s.c ∨ t < k) ∧ i+j+k=z

theorem bill {s : Fan g f} {t : Nat} {p : Pool} {z : Nat}
    (a : Account s t p z) (q : View) :
    Account s t (see p q (q s.x)) (z+spend s q) := by
  obtain ⟨hx, i,j,k,ha,hb,hc,u,h⟩ := a
  refine ⟨truthful hx q, _, _, _, advance ha q _, advance hb q _, advance hc q _, ?_, ?_⟩
  · exact u.imp id (by omega)
  · unfold spend
    omega

theorem reserve {s : Fan g f} {t n z : Nat} {p : Pool}
    (w : Win g f (t+n) p) (a : Account s t p z) : 3*(t+1) ≤ z+n := by
  induction n generalizing z p with
  | zero =>
    obtain ⟨hx,i,j,k,ha,hb,hc,u,h⟩ := a
    have ia : t < i := by
      apply Nat.lt_of_not_le
      intro h'
      exact s.neqA (suffix w hx (ha 0 (by omega)))
    have ib : t < j := by
      apply Nat.lt_of_not_le
      intro h'
      exact s.neqB (suffix w hx (hb 0 (by omega)))
    have ic : t < k := by
      rcases u with u|u
      · apply Nat.lt_of_not_le
        intro h'
        exact u (suffix w hx (hc 0 (by omega)))
      · exact u
    omega
  | succ n ih =>
    obtain ⟨q,hq,children⟩ := w
    have b := ih (children (q s.x)) (bill a q)
    have h : spend s q ≤ 1 := s.narrow q hq
    omega

theorem fork {s u : Fan g f} (apart : f s.x ≠ f u.x)
    (miss : ∀ q, legal g q → q s.x ≠ q u.x → spend s q = 0 ∨ spend u q = 0)
    {t n z v : Nat} {p : Pool} (a : Account s t p z) (b : Account u t p v)
    (left : z+n ≤ 3*(t+1)) (right : v+n ≤ 3*(t+1)) :
    ¬Win g f (t+n) p := by
  intro w
  induction n generalizing z v p with
  | zero => exact apart (suffix w a.centre (b.centre 0 (by omega)))
  | succ n ih =>
    obtain ⟨q,hq,children⟩ := w
    have A := bill a q
    have B := bill b q
    by_cases e : q s.x = q u.x
    · have sa : spend s q ≤ 1 := s.narrow q hq
      have sb : spend u q ≤ 1 := u.narrow q hq
      rw [← e] at B
      exact ih A B (by omega) (by omega) (children _)
    · rcases miss q hq e with he|he
      · have h := reserve (children _) A
        omega
      · have h := reserve (children _) B
        omega
end Fault

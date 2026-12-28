import Fault

namespace Fault
variable {g : Panel} {f : Label}

-- Confirm the leading bit. Each opposing reply on that bit spends an error.
theorem lead (D : Nat → Prop) (x : View) (lx : legal g x)
    (extra : Nat → Nat) (mono : ∀ u v, u ≤ v → extra u ≤ extra v)
    (cont : ∀ (b : Bool) (r m : Nat) (a : Pool),
        r+extra r ≤ m →
        (∀ i k, a i k → D i ∧ x i = b ∧ k ≤ r) → Win g f m a)
    (t n : Nat) (p : Pool) (yes no : Nat)
    (cap : 2*t+1+extra t ≤ n+yes+no)
    (Y : yes ≤ t+1) (N : no ≤ t+1)
    (ok : ∀ s k, p s k → D s ∧ k+(if x s then no else yes) ≤ t) :
    Win g f n p := by
  induction n generalizing p yes no
  all_goals
    by_cases h : t < yes
    · by_cases both : t < no
      · apply stop
        intro s _ k _ hs _
        have u := (ok s k hs).2
        split at u <;> omega
      apply cont true (t-no)
      · have a := mono (t-no) t (by omega)
        omega
      · intro i k h'
        obtain ⟨d,c⟩ := ok i k h'
        refine ⟨d, ?_⟩
        cases e : x i <;> simp [e] at c ⊢ <;> omega
    by_cases h' : t < no
    · apply cont false (t-yes)
      · have a := mono (t-yes) t (by omega)
        omega
      · intro i k hx
        obtain ⟨d,c⟩ := ok i k hx
        refine ⟨d, ?_⟩
        cases e : x i <;> simp [e] at c ⊢ <;> omega
    try omega
  · rename_i n ih
    refine ⟨x,lx,?_⟩
    intro b
    cases b
    · apply ih _ yes (no+1) (by omega) Y (by omega)
      intro s k hs
      obtain ⟨d,u⟩ := ok s _ hs
      refine ⟨d,?_⟩
      cases e : x s <;> simp [e,diff] at u ⊢ <;> omega
    · apply ih _ (yes+1) no (by omega) (by omega) N
      intro s k hs
      obtain ⟨d,u⟩ := ok s _ hs
      refine ⟨d,?_⟩
      cases e : x s <;> simp [e,diff] at u ⊢ <;> omega

-- Three positions, known not to be all alike. The views can include earlier flips.
structure Trio (g : Panel) (f : Label) (D : Nat → Prop) (x y z : View) : Prop where
  left : legal g x
  middle : legal g y
  right : legal g z
  variety : ∀ s, D s → x s ≠ y s ∨ y s ≠ z s
  identify : ∀ s u, D s → D u → x s=x u → y s=y u → z s=z u → f s=f u

variable {D : Nat → Prop} {x y z : View}
theorem Trio.swap (h : Trio g f D x y z) : Trio g f D x z y := by
  refine ⟨h.left,h.right,h.middle,?_, fun a b l r A B C => h.identify a b l r A C B⟩
  intro s d
  by_cases w : x s = z s
  · right
    intro same
    exact (h.variety s d).elim (fun bad => bad (w.trans same)) (fun bad => bad same.symm)
  · exact Or.inl w

private theorem flipEq {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem Trio.turn (h : Trio g f D x y z) : Trio g f D (inv z) (inv y) (inv x) := by
  refine ⟨mirror h.right,mirror h.middle,mirror h.left,?_,?_⟩
  · intro s d
    change (!z s) ≠ (!y s) ∨ (!y s) ≠ (!x s)
    rcases h.variety s d with a|a
    · right
      exact fun b => a (flipEq b.symm)
    · left
      exact fun b => a (flipEq b.symm)
  · intro a b l r A B C
    exact h.identify a b l r (flipEq C) (flipEq B) (flipEq A)

def loss (a m b : Nat) (X Y Z : Bool) :=
  (if X then a else 0) + (if Y then 0 else m) + (if Z then 0 else b)

def Covers (D : Nat → Prop) (x y z : View) (p : Pool) (a m b r : Nat) :=
  ∀ s k, p s k → D s ∧ k+loss a m b (x s) (y s) (z s) ≤ r

theorem settled {p : Pool} {a m b r : Nat} (h : Trio g f D x y z)
    (high : r < m) (ord : m ≤ b) (pay : Covers D x y z p a m b r)
    (n : Nat) : Win g f n p := by
  have force : ∀ s k, p s k → D s ∧ x s = false ∧ y s = true ∧ z s = true := by
    intro s k hs
    obtain ⟨d,u⟩ := pay s k hs
    have v := h.variety s d
    refine ⟨d,?_⟩
    cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
      simp [ex,ey,ez,loss] at u v ⊢ <;> omega
  apply stop
  intro s j t u l w
  obtain ⟨d,u1,u2,u3⟩ := force s t l
  obtain ⟨e,v1,v2,v3⟩ := force j u w
  exact h.identify s j d e (u1.trans v1.symm) (u2.trans v2.symm) (u3.trans v3.symm)
-- The signed counters are -a, m, b in sorted order, with m nonnegative.
-- c counts cancelled pairs, r counts errors still available.
theorem triple (n : Nat) (h : Trio g f D x y z) (p : Pool) (a m b c r : Nat)
    (pay : Covers D x y z p a m b r)
    (ord : m ≤ b) (left : a ≤ c+1) (right : b ≤ m+c+1)
    (span : a+b ≤ r+c+2) (room : 3*r+c+3 ≤ n+a+m+b) : Win g f n p := by
  induction n generalizing x y z p a m b c r with
  | zero =>
    apply settled h _ ord pay
    omega
  | succ n ih =>
    by_cases done : r < m
    · exact settled h done ord pay _
    have check : ∀ (w : Pool), (∀ s k, w s k → False) → Win g f n w :=
      fun w e => stop _ _ (fun i _ k _ h _ => (e i k h).elim)
    by_cases edge : a=0 ∧ m>0
    · refine ⟨x,h.left,?_⟩
      intro reply
      cases reply
      · apply ih h _ 1 m b c r <;> try omega
        intro s k z0
        obtain ⟨d,u⟩ := pay s _ z0
        refine ⟨d,?_⟩
        have spec := h.variety s d
        cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
          simp [ex,ey,ez,loss,diff] at u spec ⊢ <;> omega
      · by_cases exhausted : r = 0
        · apply check
          intro s k z0
          obtain ⟨d,u⟩ := pay s _ z0
          have spec := h.variety s d
          cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
            simp [ex,ey,ez,loss,diff] at u spec <;> omega
        apply ih h _ 0 (m-1) (b-1) c (r-1) <;> try omega
        intro s k z0
        obtain ⟨d,u⟩ := pay s _ z0
        refine ⟨d,?_⟩
        have spec := h.variety s d
        cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
          simp [ex,ey,ez,loss,diff] at u spec ⊢ <;> omega
    refine ⟨y,h.middle,?_⟩
    intro reply
    cases reply
    · by_cases empty : m=0
      · by_cases az : a=0
        · apply ih h.turn.swap _ b 0 1 c r <;> try omega
          intro s k z0
          obtain ⟨d,u⟩ := pay s _ z0
          refine ⟨d,?_⟩
          have spec := h.variety s d
          cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
            simp [ex,ey,ez,loss,diff,inv] at u spec ⊢ <;> omega
        apply ih h.turn _ b 1 a c r <;> try omega
        intro s k z0
        obtain ⟨d,u⟩ := pay s _ z0
        refine ⟨d,?_⟩
        have spec := h.variety s d
        cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
          simp [ex,ey,ez,loss,diff,inv] at u spec ⊢ <;> omega
      by_cases exhausted : r=0
      · apply check
        intro s k z0
        obtain ⟨_,u⟩ := pay s _ z0
        unfold loss at u
        cases ey : y s <;> simp [ey,diff] at u <;> omega
      apply ih h _ a (m-1) b (c+1) (r-1) <;> try omega
      intro s k z0
      obtain ⟨d,u⟩ := pay s _ z0
      refine ⟨d,?_⟩
      have spec := h.variety s d
      cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
        simp [ex,ey,ez,loss,diff] at u spec ⊢ <;> omega
    · by_cases tie : m=b
      · apply ih h.swap _ a b (m+1) c r <;> try omega
        intro s k z0
        obtain ⟨d,u⟩ := pay s _ z0
        refine ⟨d,?_⟩
        have spec := h.variety s d
        cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
          simp [ex,ey,ez,loss,diff] at u spec ⊢ <;> omega
      apply ih h _ a (m+1) b c r <;> try omega
      intro s k z0
      obtain ⟨d,u⟩ := pay s _ z0
      refine ⟨d,?_⟩
      have spec := h.variety s d
      cases ex : x s <;> cases ey : y s <;> cases ez : z s <;>
        simp [ex,ey,ez,loss,diff] at u spec ⊢ <;> omega
end Fault

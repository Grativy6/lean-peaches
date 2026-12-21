import Capacity

/- A single assignment of labels to addresses must work for every
   legal *ordered* plan of shared boundaries. The layout may be
   chosen after learning the plan, even with full future knowledge. -/
namespace Shared
open Blocks
variable {k n : Nat}

def reads (tag : Nat → Fin k) (B : Layout k n) :=
  ∀ t, t≤n → ∀ a, tag (B.site t a) = a

def serves (tag : Nat → Fin k) (n N : Nat) :=
  ∀ s : Nat → Fin k, Turns.legal s n →
    ∃ B : Layout k n, reads tag B ∧ (∀ t, t<n → B.edge t=s t) ∧
      ∀ t, t≤n → ∀ a, B.site t a < N

theorem decoded {tag : Nat → Fin k} {B : Layout k n} (h : reads tag B)
    {a z} (p : Meter.final (Print.device B) a z) : tag z = a := by
  obtain ⟨i,l,e⟩ := (contains _ _ (Nat.le_refl n) _).mp (Print.visible B p)
  rw [← e]
  exact h i l a

theorem implements {tag : Nat → Fin k} {N} (h : serves tag n N)
    {s : Nat → Fin k} (ok : Turns.legal s n) :
    ∃ D : Meter.Device k n, Meter.sized D N ∧
      (∀ a z, Meter.final D a z → tag z=a) ∧
      ∀ c, Meter.fits D c ↔ ∀ a, n+1 ≤ c a + Turns.uses s n a := by
  obtain ⟨B,r,e,g⟩ := h s ok
  refine ⟨Print.device B,?_,fun _ _ p => decoded r p,?_⟩
  · intro a z p
    obtain ⟨i,l,u⟩ := (contains _ _ (Nat.le_refl n) _).mp (Print.visible B p)
    rw [← u]
    exact g _ l _
  intro c
  rw [Print.budget,Turns.agree e]

def periodic (pos : 0<k) (j : Nat) : Fin k := ⟨j%k,Nat.mod_lt j pos⟩

/-- First occurrence of a after or at p on a periodic track. -/
def align (p : Nat) (a : Fin k) :=
  if p%k ≤ a.val then p-p%k+a.val else p-p%k+k+a.val

theorem interval (p : Nat) (a : Fin k) :
    p ≤ align p a ∧ align p a ≤ p+(k-1) := by
  have l := a.isLt
  have v := Nat.mod_le p k
  have q := Nat.mod_lt p (show 0<k by omega)
  unfold align
  split <;> omega

theorem tag_at (pos : 0<k) (p : Nat) (a : Fin k) :
    periodic pos (align p a) = a := by
  have e : p-p%k=(p/k)*k := by
    have h := Nat.mod_add_div p k
    rw [Nat.mul_comm k (p/k)] at h
    omega
  apply Fin.ext
  unfold align
  rw [e]
  split
  · change ((p/k)*k+a.val)%k = a.val
    simp [Nat.add_mod,Nat.mod_eq_of_lt a.isLt]
  · change ((p/k)*k+k+a.val)%k = a.val
    simp [Nat.add_mod,Nat.mod_eq_of_lt a.isLt]

theorem stays (pos : 0<k) {p} {a : Fin k} (h : periodic pos p=a) : align p a=p := by
  subst a
  simp [align,periodic,Nat.sub_add_cancel (Nat.mod_le p k)]

/-- Start of block t. The exit of the preceding block, if any,
    must be at least k-1 above its own entrance. -/
def start (s : Nat → Fin k) : Nat → Nat
  | 0 => 0
  | t+1 => align (start s t+(k-1)) (s t)

def slot (s : Nat → Fin k) (n t : Nat) (a : Fin k) :=
  if t<n ∧ a=s t then start s (t+1) else align (start s t) a

theorem label (pos : 0<k) (s : Nat → Fin k) (n t : Nat) (a : Fin k) :
    periodic pos (slot s n t a)=a := by
  unfold slot
  split
  · rename_i h
    rw [start,h.2]
    exact tag_at pos _ _
  exact tag_at pos _ _

theorem end_at {s : Nat → Fin k} {t} (p : t<n) :
    slot s n t (s t) = start s (t+1) := by simp [slot,p]

theorem below {s : Nat → Fin k} (a : Fin k) (n t) :
    start s t ≤ slot s n t a := by
  have h := (interval (start s t+(k-1)) (s t)).1
  rw [slot]
  split
  · rw [start];omega
  exact (interval _ _).1

def layout (pos : 0<k) {s : Nat → Fin k} (g : Turns.legal s n) : Layout k n where
  site := slot s n
  edge := s
  unique t _ a b e := by
    rw [← label pos s n t a,e,label]
  top t p a := by
    rw [end_at p,slot]
    split
    · exact Nat.le_refl _
    exact Nat.le_trans (interval _ _).2 (interval (start s t+(k-1)) (s t)).1
  bottom t p a := by rw [end_at p];exact below _ _ _
  contact t p := by
    rw [end_at p,slot,ite_eq_right (fun h => g t h.1 h.2)]
    exact stays pos (tag_at pos _ _)

theorem estimate (s : Nat → Fin k) (t : Nat) :
    start s t ≤ t*(2*(k-1)) := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    have b := (interval (start s t+(k-1)) (s t)).2
    rw [start,Nat.succ_mul]
    omega

def price (k n : Nat) := n*(2*(k-1)) + k

theorem sufficient (pos : 0<k) (n : Nat) :
    serves (periodic pos) n (price k n) := by
  intro s g
  refine ⟨layout pos g,fun t _ => label pos s n t,fun _ _ => rfl,?_⟩
  intro t l a
  change slot s n t a < price k n
  unfold price slot
  split
  · rename_i h
    have le := Nat.mul_le_mul_right (2*(k-1)) (show t+1≤n from h.1)
    have u := estimate s (t+1)
    omega
  · have le := Nat.mul_le_mul_right (2*(k-1)) l
    have u := estimate s t
    have v := (interval (start s t) a).2
    omega

end Shared

import Print

/- Make the blocks touch at prescribed labels, without wasting any
   address. The first and last labels differ. Two swaps place them. -/
namespace Compact
open Blocks

variable {k n : Nat}

def swap (i j a : Fin k) := if a=i then j else if a=j then i else a

theorem sends (i j : Fin k) : swap i j i = j := by simp [swap]

theorem twice (i j a : Fin k) : swap i j (swap i j a) = a := by
  by_cases x : a=i
  · subst a
    by_cases y : j=i <;> simp [swap,y]
  by_cases y : a=j
  · subst a
    simp [swap,x]
  simp [swap,x,y]

theorem injective (i j : Fin k) {a b} (h : swap i j a = swap i j b) : a=b := by
  simpa only [twice] using congrArg (swap i j) h

def low (hk : 2≤k) : Fin k := ⟨0,by omega⟩
def high (hk : 2≤k) : Fin k := ⟨k-1,by omega⟩

def place (hk : 2≤k) (a b x : Fin k) :=
  swap (swap a (low hk) b) (high hk) (swap a (low hk) x)

theorem first (hk : 2≤k) {a b : Fin k} (ne : a ≠ b) :
    place hk a b a = low hk := by
  have neq : low hk ≠ swap a (low hk) b :=
    fun e => ne (injective a (low hk) ((sends _ _).trans e))
  have distinct : low hk ≠ high hk := by
    intro h
    have := congrArg Fin.val h
    simp [low,high] at this
    omega
  rw [place,sends]
  exact (ite_eq_right neq).trans (ite_eq_right distinct)

theorem last (hk : 2≤k) (a b : Fin k) :
    place hk a b b = high hk := sends _ _

def left (hk : 2≤k) (s : Nat → Fin k) : Nat → Fin k
  | 0 => Counts.other hk (s 0)
  | t+1 => s t

def right (hk : 2≤k) (s : Nat → Fin k) (n t : Nat) :=
  if t<n then s t else Counts.other hk (left hk s t)

theorem separate (hk : 2≤k) {s : Nat → Fin k} (ok : Turns.legal s n) (t : Nat) :
    left hk s t ≠ right hk s n t := by
  rw [right]
  split
  · cases t with
    | zero => exact Counts.changes hk _
    | succ t => exact ok t (by assumption)
  exact (Counts.changes hk _).symm

def atLevel (hk : 2≤k) (s : Nat → Fin k) (n t : Nat) (a : Fin k) : Nat :=
  t*(k-1) + (place hk (left hk s t) (right hk s n t) a).val

theorem band (hk : 2≤k) (s : Nat → Fin k) (n t) (a : Fin k) :
    t*(k-1) ≤ atLevel hk s n t a ∧ atLevel hk s n t a ≤ (t+1)*(k-1) := by
  unfold atLevel
  rw [Nat.succ_mul]
  omega

theorem endAt (hk : 2≤k) (s : Nat → Fin k) {t} (p : t<n) :
    atLevel hk s n t (s t) = (t+1)*(k-1) := by
  rw [atLevel,right,ite_eq_left p,last,Nat.succ_mul]
  rfl

def layout (hk : 2≤k) {s : Nat → Fin k} (ok : Turns.legal s n) : Layout k n where
  site := atLevel hk s n
  edge := s
  unique t _ _ _ e := injective _ _ (injective _ _ (Fin.ext (Nat.add_left_cancel e)))
  top t p a := by rw [endAt hk s p]; exact (band _ _ _ _ _).2
  bottom t p b := by rw [endAt hk s p]; exact (band _ _ _ _ _).1
  contact t p := by
    rw [endAt hk s p,atLevel,show s t=left hk s (t+1) by rfl,
      first hk (separate hk ok (t+1))]
    exact Nat.add_zero _

def length (k n : Nat) := (n+1)*(k-1)+1

theorem fits_length (hk : 2≤k) {s : Nat → Fin k} (ok : Turns.legal s n) :
    Meter.sized (Print.device (layout hk ok)) (length k n) := by
  intro a z p
  obtain ⟨t,l,e⟩ := (contains _ _ (Nat.le_refl n) _).mp (Print.visible _ p)
  change atLevel hk s n t a=z at e
  have h := (band hk s n t a).2
  have m := Nat.mul_le_mul_right (k-1) (show t+1≤n+1 by omega)
  unfold length
  omega

end Compact

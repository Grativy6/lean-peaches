import Std
namespace Repair

abbrev Bits := Nat → Bool
abbrev Stock := Nat → Bool → Bool

/-- The table retains its prescribed output at each input. Stock i x
adds permission for the other output at that input. -/
def allowed (g : Bits) (s : Stock) (i : Nat) (x y : Bool) :=
  y = xor x (g i) ∨ s i x = true
def Draw (n : Nat) (g : Bits) (s : Stock) (w : Bits) :=
  w n = w 0 ∧ ∀ i < n, allowed g s i (w i) (w (i+1))
def Supports (n : Nat) (g : Bits) (s : Stock) :=
  ∀ i < n, ∀ x y, allowed g s i x y →
    ∃ w, Draw n g s w ∧ w i=x ∧ w (i+1)=y

def prefixBit (g : Bits) : Bits
  | 0 => false
  | i+1 => xor (prefixBit g i) (g i)
def change (g : Bits) (w : Bits) : Bits := fun i => xor (w i) (prefixBit g i)
def labels (g : Bits) (s : Stock) : Stock := fun i x => s i (xor x (prefixBit g i))

/-- In these coordinates the old tables copy their input.
Only additional permissions can change a value. -/
def lets (s : Stock) (i : Nat) (x y : Bool) := y=x ∨ s i x=true
def Walk (n : Nat) (p : Bool) (s : Stock) (w : Bits) :=
  w n = xor (w 0) p ∧ ∀ i < n, lets s i (w i) (w (i+1))
def full (n : Nat) (p : Bool) (s : Stock) :=
  ∀ i < n, ∀ x y, lets s i x y → ∃ w, Walk n p s w ∧ w i=x ∧ w (i+1)=y

theorem undo (g w : Bits) (i : Nat) : change g (change g w) i = w i := by
  unfold change
  cases w i <;> cases prefixBit g i <;> rfl
theorem label_undo (g : Bits) (s : Stock) (i : Nat) (x : Bool) :
    labels g (labels g s) i x = s i x := by
  unfold labels
  cases x <;> cases prefixBit g i <;> rfl

theorem line (g : Bits) (s : Stock) (i : Nat) (x y : Bool) :
    allowed g s i x y ↔ lets (labels g s) i (xor x (prefixBit g i)) (xor y (prefixBit g (i+1))) := by
  unfold allowed lets labels
  rw [prefixBit]
  cases x <;> cases y <;> cases prefixBit g i <;> cases g i <;> simp

theorem switch (n : Nat) (g : Bits) (s : Stock) (w : Bits) :
    Draw n g s w ↔ Walk n (prefixBit g n) (labels g s) (change g w) := by
  have endpts : change g w n=xor (change g w 0) (prefixBit g n) ↔ w n=w 0 := by
    unfold change
    rw [show prefixBit g 0=false from rfl]
    cases w n <;> cases w 0 <;> cases prefixBit g n <;> decide
  exact ⟨fun ⟨e,h⟩ => ⟨endpts.mpr e,fun i a => (line ..).mp (h i a)⟩,
         fun ⟨e,h⟩ => ⟨endpts.mp e,fun i a => (line ..).mpr (h i a)⟩⟩

theorem recode (n : Nat) (g : Bits) (s : Stock) :
    Supports n g s ↔ full n (prefixBit g n) (labels g s) := by
  have twice (x y : Bool) : xor (xor x y) y = x := by cases x <;> cases y <;> rfl
  constructor
  · intro ok i a x y p
    have r := line g s i (xor x (prefixBit g i)) (xor y (prefixBit g (i+1)))
    rw [twice,twice] at r
    obtain ⟨w,h,u,v⟩ := ok i a _ _ (r.mpr p)
    exact ⟨_,(switch ..).mp h,by simp only [change,u,twice],by simp only [change,v,twice]⟩
  · intro ok i a x y p
    obtain ⟨w,h,u,v⟩ := ok i a _ _ ((line ..).mp p)
    have eq : change g (change g w) = w := funext (undo g w)
    refine ⟨change g w,(switch ..).mpr (by rw [eq];exact h),?_,?_⟩
    · simp only [change,u,twice]
    · simp only [change,v,twice]
end Repair

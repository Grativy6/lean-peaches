import FalseTotals
open Window.Missing
noncomputable section
set_option maxHeartbeats 2000000

namespace LaterLabels

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def allN (f : Nat → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def matchTotal (m l d n : Nat) := (words m l d n).card=2*m-2
def rawTotal (m l d n : Nat) := (support (2*m) l d n).card=2*m-2
def faithful := Faithful

def Listed : Nat → Prop :=
fun m => either (eqN m 7) (eqN m 23)

def ReturnAfter : Nat → Nat → Prop :=
fun m q => allN (fun l => allN (fun d => allN (fun n =>
  iffP (faithful m l d n) (both (matchTotal m l d n) (matchTotal m l (plusN d q) n)))))

def TranslationLaw : Prop :=
allN (fun m => allN (fun l => allN (fun d => allN (fun n => implies (Listed m)
  (iffP (matchTotal m l d n) (rawTotal m l d n))))))

def FourteenLaw : Prop :=
allN (fun l => allN (fun d => allN (fun n =>
  iffP (matchTotal 7 l d n) (either (faithful 7 l d n)
    (both (eqN l 4) (both (leN 3 d) (leN d 11)))))))

def FortySixLaw : Prop :=
allN (fun l => allN (fun d => allN (fun n =>
  iffP (matchTotal 23 l d n) (either (faithful 23 l d n)
    (either (both (eqN l 6) (eqN d 5))
            (both (eqN l 7) (either (eqN d 9) (eqN d 10))))))))

def PersistenceLaw : Prop :=
allN (fun m => allN (fun l => allN (fun d => allN (fun n =>
  implies (Listed m) (iffP (faithful m l d n)
    (allN (fun j => matchTotal m l (plusN d j) n)))))))

def PriceLaw : Prop :=
allN (fun q => both (iffP (ReturnAfter 7 q) (leN 9 q))
                    (iffP (ReturnAfter 23 q) (leN 2 q)))

theorem translation_law : TranslationLaw := by
  intro m l d n M
  have odd : m%2=1 := by rcases M with rfl | rfl <;> decide
  unfold iffP matchTotal rawTotal
  rw [Window.Missing.same_count odd]

theorem fourteen_law : FourteenLaw := by
  exact Window.Missing.all14

theorem forty_six_law : FortySixLaw := by
  exact Window.Missing.all46

theorem persistence_law : PersistenceLaw := by
  intro m l d n M
  rcases M with rfl | rfl
  · change Faithful 7 l d n ↔ ∀ j, (words 7 l (d+j) n).card=12
    refine (Window.Missing.exact14 l d n).trans ?_
    simp only [all14,exact14]
    constructor
    · intro h j
      omega
    · intro h
      have := h 0
      have := h 12
      omega
  · change Faithful 23 l d n ↔ ∀ j, (words 23 l (d+j) n).card=44
    refine (Window.Missing.exact46 l d n).trans ?_
    simp only [all46,exact46]
    constructor
    · intro h j
      omega
    · intro h
      have := h 0
      have := h 11
      omega

theorem price_law : PriceLaw := by
  intro q
  constructor
  · change (∀ l d n, Faithful 7 l d n ↔
        (words 7 l d n).card=12 ∧ (words 7 l (d+q) n).card=12) ↔ 9≤q
    simp only [all14,exact14]
    constructor
    · intro H
      have := H 4 3 0
      omega
    · intro h l d n
      omega
  · change (∀ l d n, Faithful 23 l d n ↔
        (words 23 l d n).card=44 ∧ (words 23 l (d+q) n).card=44) ↔ 2≤q
    simp only [all46,exact46]
    constructor
    · intro H
      have := H 7 9 0
      omega
    · intro h l d n
      omega

end LaterLabels

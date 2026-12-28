import FiveMarks
open ClosingTime ClosingTime.EveryBook

namespace FivePrices

def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def detector (m : Nat) := ∃ t : Book → Fin m, Detects 2 t
def chooseTag (m : Nat) (p : (Book → Fin m) → Prop) := ∃ tag, p tag
def ok (m : Nat) (tag : Book → Fin m) := Detects 2 tag
def anyBook (f : Book → Prop) := ∀ z : Book, z.Nodup → f z
def anyMark (m : Nat) (p : Fin m → Prop) := ∃ v, p v
def coversBoth (m : Nat) (tag : Book → Fin m) (z : Book) (v : Fin m) :=
  ∀ k, 0 < k → k ≤ 2 → ∃ x, Possible 2 x z ∧ lost x z = k ∧ tag x = v

def Flexible : Nat → Prop :=
fun m => chooseTag m (fun t => both (ok m t)
  (anyBook (fun z => anyMark m (fun v => coversBoth m t z v))))

def Fixed : Nat → Prop :=
fun m => chooseTag m (fun t => both (ok m t)
  (anyMark m (fun v => anyBook (fun z => coversBoth m t z v))))

def MinimumLaw : Prop :=
allN (fun m => iffP (detector m) (leN 3 m))

def FiveLaw : Prop :=
allN (fun m => iffP (Flexible m) (leN 5 m))

def NoCommonLaw : Prop :=
allN (fun m => negP (Fixed m))

theorem minimum_law : MinimumLaw := by
  intro m
  exact ClosingTime.minimum 2 m

theorem five_law : FiveLaw := by
  intro m
  exact ClosingTime.EveryBook.five_iff (m := m)

theorem no_common_law : NoCommonLaw := by
  rintro m ⟨_,test,same⟩
  exact no_constant_reading (by decide : 0 < 2) test same

end FivePrices

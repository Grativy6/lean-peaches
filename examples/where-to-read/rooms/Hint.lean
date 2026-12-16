import TwentyTwo

/-! One bit about the test can choose which one-bit function of
the earlier reading to send. The full list of useful prime hints
is finite although the test, target and proposed prime are unbounded. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt

def clue (r g : ℕ) := decide (r ∣ g)
def keys : List ℕ := [29,31,37,53]

def Hint (r : ℕ) (f : Bool → ℕ → ZMod 2) :=
  Decodes (fun a : AtGap 22 => f (clue r a.val.g) (prior a.val))
    (fun a => a.val.p) (fun a => (clue r a.val.g,current a.val))

/-- A proper two-color table in each of the eight branches. -/
def marked (r : ℕ) (yes : Bool) : List ℕ :=
  if r = 29 then if yes then [29,53] else [31,37,61]
  else if r = 31 then if yes then [29,31,61] else [37,41,43,47]
  else if r = 37 then if yes then [31,37] else [29,31,61]
  else if yes then [31,37] else [37,41,43,47]

def binary (r : ℕ) (s : Bool) (p : ℕ) : ZMod 2 :=
  if p ∈ marked r s then 1 else 0

abbrev can (r : ℕ) (s : Bool) (p q : ℕ) :=
  if s then (r ∣ (p+22).choose 23 ↔ r ∣ (q+22).choose 23) else (r ≠ p ∧ r ≠ q)

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

theorem checked_colors : ∀ r ∈ keys, ∀ s : Bool, ∀ p ∈ pool 22, ∀ q ∈ pool 22,
    meets 22 p q → can r s p q → binary r s p ≠ binary r s q := by decide +kernel

theorem row (a : AtGap 22) : a.val.n = a.val.p+22 := by
  have h := a.property
  have le := a.val.ok.2.1
  unfold gap at h
  omega

theorem present_iff (a : AtGap 22) {r : ℕ} (yes : clue r a.val.g = true) :
    r ∣ current a.val ↔ r ∣ (a.val.p+22).choose 23 := by
  have h : r ∣ a.val.g := of_decide_eq_true yes
  rw [current,ask,a.property,row a,reading,Nat.dvd_gcd_iff]
  exact and_iff_right h

theorem avoid (a : AtGap 22) {r : ℕ} (no : clue r a.val.g = false) :
    r ≠ a.val.p := by
  intro eq
  have h : r ∣ a.val.g := eq.symm ▸ a.val.hit
  simp [clue,h] at no

theorem hit_color {r : ℕ} (key : r ∈ keys) {s : Bool} (a b : AtGap 22)
    (lo : a.val.p < b.val.p) (same : current a.val = current b.val)
    (x : clue r a.val.g = s) (y : clue r b.val.g = s) :
    binary r s a.val.p ≠ binary r s b.val.p := by
  have edge : meets 22 a.val.p b.val.p := ⟨lo,ordered a b lo same⟩
  have big : gap a.val + 1 < a.val.p := a.val.ok.2.2
  rw [a.property] at big
  have pair := small a.val.ok.1 b.val.ok.1 big edge
  apply checked_colors r key s _ pair.1 _ pair.2 edge
  cases s with
  | false => exact ⟨avoid a x,avoid b y⟩
  | true =>
    change r ∣ (a.val.p+22).choose 23 ↔ r ∣ (b.val.p+22).choose 23
    rw [← present_iff a x,← present_iff b y,same]

theorem works {r : ℕ} (key : r ∈ keys) :
    Hint r (fun s => stamp 22 (binary r s)) := by
  apply (decodes_iff ..).mpr
  intro a b tag pair
  have same : current a.val = current b.val := congrArg Prod.snd pair
  have eq : clue r a.val.g = clue r b.val.g := congrArg Prod.fst pair
  change stamp 22 (binary r (clue r a.val.g)) (prior a.val) =
      stamp 22 (binary r (clue r b.val.g)) (prior b.val) at tag
  rw [eq] at tag
  let s := clue r b.val.g
  have matchBit : binary r s a.val.p = binary r s b.val.p := by
    rw [←difference a (binary r s),←difference b (binary r s),same]
    exact congrArg (fun t => stamp 22 (binary r s) (current b.val) - t) tag
  change a.val.p=b.val.p
  rcases lt_trichotomy a.val.p b.val.p with lt|e|gt
  · exact False.elim (hit_color key a b lt same eq rfl matchBit)
  · exact e
  · exact False.elim (hit_color key b a gt same.symm rfl eq matchBit.symm)

#print axioms checked_colors
#print axioms works
end PrimeWorkshop.Loop

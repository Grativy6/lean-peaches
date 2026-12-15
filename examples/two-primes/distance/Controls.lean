import OnTheLine

/-! One Green, five-stop delay, and an outside-interval counterexample. -/
namespace PrimeWorkshop.Green
open CleanPeaches.FirstDifferent

theorem one_green {Q A : Type*} {D : Desk Q} {answer : Q → A}
    (C : Desk.Choice D answer) (same : D.r = D.l) (n : ℕ) :
    Equivalent (D.fare n) answer D.rows [D.leader,C.v] := by
  have r : D.rate = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (D.below D.r (q := D.leader) (by simp [Desk.rows])).trans
      (by rw [same,D.cheap])
  exact (C.cutoff n).mpr (.inr (.inr (.inl r)))

/-- Coordinates are offsets from the first Green. Adding 10 recovers
the public seven-stop family with two intermediate Quiet points removed. -/
def five (m : ℕ) (large : 30 ≤ m) : Line.Layout where
  span := 3*m-6
  a := 3
  b := 4
  c := m
  extra := []
  order := by decide
  next := by omega
  different := by omega
  space := by omega
  inside := by simp

theorem five_delay (m n : ℕ) (large : 30 ≤ m) :
    let L := five m large
    Equivalent ((Line.desk L).fare n) id (Line.desk L).rows [L.a,Line.right L] ↔
      n < 2*m-6 := by
  dsimp only
  rw [Line.criterion]
  simp only [five,Nat.reduceSub,Nat.div_one]
  omega

/-- Green at 4 and 7, Quiet at 1, 5 and 9. The anchor is 5 and the
first saved rival is 9. Changing from 7 to 4 through 5 beats the
route that returns to 7 every time. -/
def outside : Desk ℕ where
  base := 1
  leader := 5
  rest := [1,9]
  l q := q - 4 + (4-q) - 1
  r q := q - 7 + (7-q) - 1
  cheap := by decide

def outsideChoice : Desk.Choice outside id where
  v := 9
  w := 1
  vin := by decide
  win := by decide
  vdiff := by decide
  wdiff := by decide
  atStart := by decide
  onReturn := by decide

theorem outside_values :
    outsideChoice.margin = 2 ∧ outsideChoice.direct = 3 ∧
    outside.rate = 1 ∧ outside.bridge = 1 ∧
    outside.fare 4 9 = 8 ∧ outside.fare 4 1 = 9 := by decide +kernel

theorem no_mistake (n : ℕ) : Equivalent (outside.fare n) id outside.rows [5,9] := by
  have h := outsideChoice.cutoff n
  exact h.mpr (.inr (.inl (by decide)))

#print axioms one_green
#print axioms five_delay
#print axioms outside_values
#print axioms no_mistake
end PrimeWorkshop.Green

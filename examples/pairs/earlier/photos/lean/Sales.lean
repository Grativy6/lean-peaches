import Tally
namespace Clues
open TwoCovers ThreeCovers

def other (s a i j : Nat) := decide (Sale s j i ≠ Sale s a i)
def away (p : Mask) (a j : Nat) := p j && decide (j≠a)
def rivals (p : Mask) (s a i j : Nat) := p j && other s a i j
def matchesAt (p : Mask) (s a i j : Nat) := p j && !other s a i j
def diff (m : Nat) (p : Mask) (s a i : Nat) := Width m (rivals p s a i)
def safe (m h s a : Nat) (p : Mask) :=
  ∀ i≤m, h ≤ diff m p s a i
def strong (m h s a : Nat) (p : Mask) :=
  safe m h s a p ∧ ∀ i≤m, h ≤ Width m (matchesAt p s a i)

theorem apart (m : Nat) (p : Mask) (s a i : Nat) :
    diff m p s a i + Width m (matchesAt p s a i) = Width m p := by
  unfold diff Width
  change sum m _ + sum m _ = sum m _
  rw [← sum_add]
  apply equal
  intro j _
  unfold rivals matchesAt
  cases p j <;> cases other s a i j <;> rfl

theorem neighbor (s a j : Nat) :
    asN (other s a a j) + asN (other s a (a+1) j) = if j=a then 0 else 1 := by
  unfold other Sale parity plus passed asN
  simp only [decide_eq_true_eq]
  by_cases e : j=a
  · subst j;simp
  by_cases l : a<j
  · simp only [ite_eq_left (Nat.le_of_lt l),ite_eq_left (show a+1≤j from l),
      ite_eq_left (Nat.le_refl a),ite_eq_right (show ¬a+1≤a by omega),ite_eq_right e]
    split <;> split <;> omega
  · simp only [ite_eq_right (show ¬a≤j by omega),ite_eq_right (show ¬a+1≤j by omega),
      ite_eq_left (Nat.le_refl a),ite_eq_right (show ¬a+1≤a by omega),ite_eq_right e]
    split <;> split <;> omega

theorem two_sides (m : Nat) (p : Mask) (s a : Nat) :
    diff m p s a a + diff m p s a (a+1) = Width m (away p a) := by
  unfold diff Width
  change sum m _ + sum m _ = sum m _
  rw [← sum_add]
  apply equal
  intro j _
  unfold rivals away
  cases p j with
  | false => rfl
  | true =>
    simp only [Bool.true_and,neighbor]
    by_cases e : j=a <;> simp [e,asN]

theorem missing {m h s a : Nat} {p : Mask} (A : a<m) (H : safe m h s a p) :
    2*h ≤ Width m (away p a) := by
  have l := H a (by omega)
  have r := H (a+1) A
  rw [← two_sides m p s a];omega

theorem step_other (s j i : Nat) (I : 0<i) :
    asN (other s 0 (i+1) j) + (if i%2=0 then mark i j else 0) =
    asN (other s 0 i j) + (if i%2=1 then mark i j else 0) := by
  unfold other Sale parity plus passed asN mark
  simp only [decide_eq_true_eq,ite_eq_right (show ¬i≤0 by omega),ite_eq_right (show ¬i+1≤0 by omega)]
  by_cases e : j=i
  · subst j
    simp only [ite_true,ite_eq_right (show ¬i+1≤i by omega)]
    (repeat' split) <;> omega
  · simp only [ite_eq_right e,ite_self,Nat.add_zero]
    by_cases l : i≤j
    · rw [ite_eq_left l,ite_eq_left (by omega : i+1≤j)]
      split <;> split <;> omega
    · rw [ite_eq_right l,ite_eq_right (by omega : ¬i+1≤j)]
      split <;> split <;> omega

theorem move (m s i : Nat) (p : Mask) (I : 0<i) (L : i<m) :
    diff m p s 0 (i+1) + (if i%2=0 then asN (p i) else 0) =
    diff m p s 0 i + (if i%2=1 then asN (p i) else 0) := by
  have a (e : Bool) : sum m (fun j => if e then mark i j else 0) = asN e := by
    cases e
    · simpa [asN] using const m 0
    · simpa [L,asN] using at_mark m i
  have lift (v : Nat) :
      (if i%2=v then asN (p i) else 0) =
      sum m (fun j => if i%2=v then if p j then mark i j else 0 else 0) := by
    rw [← a (p i)]
    split
    · apply equal
      intro j _
      by_cases e : j=i
      · subst j;rfl
      simp [mark,e]
    · simpa using (const m 0).symm
  rw [lift 0,lift 1]
  unfold diff Width
  change sum m _ + sum m _ = sum m _ + sum m _
  rw [← sum_add,← sum_add]
  apply equal
  intro j _
  unfold rivals
  cases p j with
  | false => simp
  | true => simpa using step_other s j i I
end Clues

import Flexible
open DrawBatches

namespace LostRound

def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def beforeN (a : Nat) := a-1
def search (n r t : Nat) := Flexible n r t (fun p => p ≤ n)
def pow2 (k : Nat) := 2^k

def TodayLaw : Prop :=
both (negP (search 100 6 7)) (search 100 7 7)

def SequentialLaw : Prop :=
allN (fun n => allN (fun k => iffP (search n k k)
  (leN (nextN n) (pow2 k))))

def LostLaw : Prop :=
allN (fun n => allN (fun k => iffP (search n (nextN k) (plusN k 2))
  (leN (nextN n) (timesN 3 (pow2 k)))))

def LastLaw : Prop :=
allN (fun k => both
  (search (beforeN (timesN 3 (pow2 k))) (nextN k) (plusN k 2))
  (negP (search (timesN 3 (pow2 k)) (nextN k) (plusN k 2))))

theorem today_law : TodayLaw := by
  exact DrawBatches.even_today

theorem sequential_law : SequentialLaw := by
  intro n k
  unfold iffP search leN nextN pow2
  rw [flexible_iff]
  cases k with
  | zero => rfl
  | succ k =>
    rw [plan,ite_eq_right (by omega),spread_capacity,Nat.div_self (by omega),Nat.mod_self]
    simp

theorem lost_law : LostLaw := by
  intro n k
  unfold iffP search leN plusN nextN timesN pow2
  rw [flexible_iff]
  cases k with
  | zero => rfl
  | succ k =>
    let a := k+1+1
    have lo : 1 < a := by unfold a;omega
    have eq : (k+1+2) = 1+a := by unfold a;omega
    rw [plan, ite_eq_right (by omega), spread_capacity, eq, Nat.add_div_right _ (by omega : 0<a),
      Nat.add_mod_right, Nat.mod_eq_of_lt lo, Nat.div_eq_of_lt lo]
    simp

theorem last_law : LastLaw := by
  intro k
  unfold both negP search nextN plusN timesN beforeN pow2
  have h (n : Nat) : Flexible n (k+1) (k+2) (fun p => p ≤ n) ↔ n+1 ≤ 3*2^k :=
    lost_law n k
  rw [h,h]
  have z := Nat.two_pow_pos k
  omega

end LostRound

import Deficit

/-! A single counter on the surviving list. All table values here are
DEFICITS. The reader knows the number of visits, so it knows the full
grid total and can subtract the received residue. -/
namespace SevenCounters
open Seven BinarySlices.Ticket LostDigits CleanPeaches.CorpusReceipt

def plain (q : ℕ) : Weights := fun r =>
  [q-4,1,q-4,0,4,4,0][r]?.getD 0
def tagged : Weights := fun r => [3,0,3,5,16,16,5][r]?.getD 0

def bucket (a b c : List ℕ) (v : ℕ) : Option Model :=
  if v ∈ a then some 0 else if v ∈ b then some 1 else if v ∈ c then some 2 else none

def code26 := bucket [2,3,6,10,20,21,24,25] [0,11,14,15,18,19,22,23] [1,4,5,8,9,12,16]
def code29 := bucket [2,3,6,10,23,24,27,28] [0,14,17,18,21,22,25,26] [1,4,5,8,9,12,16]
def code20 : ℕ → ℕ → Option Model
  | 0 => bucket [0] [6] [12]
  | 1 => bucket [0,3,5,16] [2,6,9,11] [8,12,15,17]
  | 2 => bucket [1,3,6,8,12] [7,9,11,14,18] [0,2,4,13,15]
  | 3 => bucket [4,6,8,11,17] [3,7,10,12,14] [0,5,9,16,18]
  | _ => fun _ => none

def test (i : Model) (b n : ℕ) : Bool :=
  let z := (extra i b n).card
  decide (3 < z) ||
    (code26 (points i b n (plain 26) % 26) == some i &&
     code29 (points i b n (plain 29) % 29) == some i &&
     code20 z (points i b n tagged % 20) == some i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem all_starts :
    ∀ i : Model, ∀ b : Fin 66, ∀ n : Fin 6, test i b n = true := by decide +kernel

def subtract (q known sent : ℕ) := (known%q + q - sent)%q

theorem subtract_eq {q a b c : ℕ} (pos : 0 < q) (eq : a+b=c) :
    subtract q c (a%q) = b%q := by
  subst c
  have lo := Nat.mod_lt a pos
  have hi := Nat.mod_lt b pos
  unfold subtract
  rw [Nat.add_mod]
  by_cases h : a%q+b%q < q
  · rw [Nat.mod_eq_of_lt h,show a%q+b%q+q-a%q = b%q+q by omega]
    simp
  have e : (a%q+b%q)%q = a%q+b%q-q := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [e,show a%q+b%q-q+q-a%q = b%q by omega]
  simp

def decode (q : ℕ) (w : Weights) (k value : ℕ) :=
  subtract q (report w (full (2^(6*k+4)))) value

theorem recovered {k : ℕ} {i : Model} {s : Finset ℕ}
    (cut : stretch 3 (row (2^(6*k+4)) i) s) :
    code26 (decode 26 (plain 26) k (report (plain 26) s % 26)) = some i ∧
    code29 (decode 29 (plain 29) k (report (plain 29) s % 29)) = some i ∧
    code20 (4*2^(6*k+4)-s.card) (decode 20 tagged k (report tagged s % 20)) = some i := by
  obtain ⟨m,h⟩ := standard k
  obtain ⟨b,u,n,v,size,len,bill⟩ := transfer_score m h cut
  have claim := all_starts i ⟨b,by omega⟩ ⟨n,by omega⟩
  change test i b n = true at claim
  simp only [test,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at claim
  unfold decode
  rw [subtract_eq (by decide : 0 < 26) (bill _),subtract_eq (by decide : 0 < 29) (bill _),
      subtract_eq (by decide : 0 < 20) (bill _),
      show 4*2^(6*k+4)-s.card = (extra i b n).card by omega]
  exact and_assoc.mp (claim.resolve_left (by omega))

abbrev Case (k : ℕ) := LostDigits.File (6*k+4) 3
def who {k : ℕ} (x : Case k) := x.val.1
def counter {k : ℕ} (x : Case k) := report (plain 26) x.val.2 % 26
def withCount {k : ℕ} (x : Case k) := (x.val.2.card,report tagged x.val.2 % 20)

theorem one_counter (k : ℕ) :
    Decodes (fun _ : Case k => ()) who counter := by
  apply (decodes_iff ..).mpr
  intro x y _ eq
  have a := (recovered (k:=k) x.property).1
  have b := (recovered (k:=k) y.property).1
  unfold counter at eq
  rw [eq] at a
  exact Option.some.inj (a.symm.trans b)

theorem length_counter (k : ℕ) :
    Decodes (fun _ : Case k => ()) who withCount := by
  apply (decodes_iff ..).mpr
  intro x y _ eq
  have a := (recovered (k:=k) x.property).2.2
  have b := (recovered (k:=k) y.property).2.2
  obtain ⟨size,points⟩ := Prod.mk.inj eq
  rw [size,points] at a
  exact Option.some.inj (a.symm.trans b)

#print axioms recovered
#print axioms one_counter
#print axioms length_counter
end SevenCounters

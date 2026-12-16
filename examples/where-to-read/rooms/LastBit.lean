import WhichHint

/-! In this arithmetic a test chosen equal to the last reading
recreates the last reading. Removing the other factors cannot
alter the large prime support of the earlier reading. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt
open Finset
variable {d r : ℕ}

def trim (a : AtGap d) : AtGap d :=
  ⟨⟨a.val.n,a.val.p,current a.val,a.val.ok,divides _⟩,a.property⟩

theorem same_reading (a : AtGap d) : current (trim a).val = current a.val := by
  change Nat.gcd (current a.val) (a.val.n.choose (ask a.val)) = current a.val
  exact Nat.gcd_eq_left (Nat.gcd_dvd_right ..)

theorem same_support (a : AtGap d) :
    high d (prior (trim a).val) = high d (prior a.val) := by
  have eq := one_more (trim a)
  rw [same_reading,one_more a] at eq
  have out (w : AtGap d) : w.val.p ∉ high d (prior w.val) :=
    fun h => absent _ ((member (before_pos _)).mp h).1.2
  have e := congrArg (fun S : Finset ℕ => S.erase a.val.p) eq
  change (insert a.val.p (high d (prior a.val))).erase a.val.p =
    (insert (trim a).val.p (high d (prior (trim a).val))).erase (trim a).val.p at e
  rw [erase_insert (out a),erase_insert (out (trim a))] at e
  exact e.symm

/-- A selector based on the last reading can be sent as a question.
Neither party needs the test number in this version. -/
def Reply (r : ℕ) (f : Bool → ℕ → ZMod 2) :=
  Decodes (fun a : AtGap 22 => f (clue r (current a.val)) (prior a.val))
    (fun a => a.val.p) (fun a => current a.val)

theorem last_works (key : r ∈ keys) : Reply r (fun s => stamp 22 (binary r s)) := by
  apply (decodes_iff ..).mpr
  intro x y tag last
  change current x.val = current y.val at last
  have transfer (a : AtGap 22) :
      stamp 22 (binary r (clue r (trim a).val.g)) (prior (trim a).val) =
      stamp 22 (binary r (clue r (current a.val))) (prior a.val) := by
    unfold stamp
    rw [same_support]
    rfl
  have bit : clue r (trim x).val.g = clue r (trim y).val.g := congrArg (clue r) last
  have eq := (same_reading x).trans (last.trans (same_reading y).symm)
  exact (decodes_iff ..).mp (works key) (trim x) (trim y)
    ((transfer x).trans (tag.trans (transfer y).symm)) (Prod.ext bit eq)

theorem prime_replies (pr : r.Prime) : (∃ f, Reply r f) ↔ r ∈ keys := by
  constructor
  · rintro ⟨f,ok⟩
    apply forced (f:=f) pr
    intro x y a b last eq
    rw [a,b] at eq
    exact (decodes_iff ..).mp ok x y eq last
  · exact fun m => ⟨_,last_works m⟩

/-- A sender using the test and a receiver using the last reading
can disagree about which binary checksum to use. -/
def line41 : AtGap 22 :=
  ⟨⟨63,41,43993,by norm_num [target],by decide⟩,rfl⟩
def line29 : AtGap 22 :=
  ⟨⟨51,29,1189,by norm_num [target],by decide⟩,rfl⟩

def message (w : AtGap 22) (z : ℕ) :=
  stamp 22 (binary 37 (clue 37 z)) (prior w.val)

theorem crossed :
    current line41.val = 1189 ∧ current line29.val = 1189 ∧
    prior line41.val = 29 ∧ prior line29.val = 41 ∧
    message line41 line41.val.g = 0 ∧ message line29 1189 = 0 ∧
    message line41 1189 = 1 ∧ line41.val.p ≠ line29.val.p := by decide +kernel

#print axioms prime_replies
#print axioms crossed
#print axioms same_support
#print axioms last_works
end PrimeWorkshop.Loop

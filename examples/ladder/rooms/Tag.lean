import Range

/-! A bit about the loss. At six visits the fixed short table needs
to distinguish three from each smaller cut. -/
namespace SevenCounters
open Seven Finset BinarySlices.Ticket LostDigits CleanPeaches.CorpusReceipt

def countLost {k : ℕ} (x : Case k) := 4*2^(6*k+4)-x.val.2.card
def code {k : ℕ} (x : Case k) := residue shortTable 20 x.val.2

def trial (i : Model) (a b : ℕ) (cost : (Icc a b ∩ row 16 i).card ≤ 3) : Case 0 :=
  ⟨(i,row 16 i \ Icc a b),trim cost⟩

def zero : Case 0 := trial 2 66 66 (by decide +kernel)
def first : Case 0 := trial 0 8 8 (by decide +kernel)
def second : Case 0 := trial 1 15 17 (by decide +kernel)
def zMate : Case 0 := trial 1 15 18 (by decide +kernel)
def fMate : Case 0 := trial 1 2 4 (by decide +kernel)
def sMate : Case 0 := trial 2 2 4 (by decide +kernel)

set_option maxHeartbeats 10000000 in
theorem twins :
    countLost zero = 0 ∧ countLost first = 1 ∧ countLost second = 2 ∧
    countLost zMate = 3 ∧ countLost fMate = 3 ∧ countLost sMate = 3 ∧
    code zero = code zMate ∧ code first = code fMate ∧ code second = code sMate ∧
    who zero ≠ who zMate ∧ who first ≠ who fMate ∧ who second ≠ who sMate := by
  decide +kernel

theorem cut_bound {k : ℕ} (x : Case k) : countLost x ≤ 3 := by
  obtain ⟨big,per⟩ := standard k
  obtain ⟨_,_,_,_,size,len,_⟩ := transfer_score big per x.property
  unfold countLost
  omega

theorem tag_iff {T : Type} (t : ℕ → T) :
    (∀ k, Decodes (fun x : Case k => t (countLost x)) who code) ↔
    t 0 ≠ t 3 ∧ t 1 ≠ t 3 ∧ t 2 ≠ t 3 := by
  constructor
  · intro works
    have ok := (decodes_iff ..).mp (works 0)
    obtain ⟨a,b,c,d,e,f,az,bf,cs,na,nb,nc⟩ := twins
    exact ⟨fun eq => na (ok zero zMate (by rw [a,d,eq]) az),
      fun eq => nb (ok first fMate (by rw [b,e,eq]) bf),
      fun eq => nc (ok second sMate (by rw [c,f,eq]) cs)⟩
  rintro ⟨a,b,c⟩ k
  have only (n : ℕ) (small : n ≤ 3) : t n = t 3 → n = 3 := by
    interval_cases n <;> simp_all
  apply (decodes_iff ..).mpr
  intro x y eq bits
  have same : countLost x = 3 ↔ countLost y = 3 := by
    constructor
    · intro h
      exact only _ (cut_bound y) (eq.symm.trans (congrArg t h))
    intro h
    exact only _ (cut_bound x) (eq.trans (congrArg t h))
  apply (decodes_iff ..).mp (one_bit k 20 (Or.inl rfl)) x y _ bits
  change decide (countLost x = 3) = decide (countLost y = 3)
  simp only [same]

def largerB := trial 1 0 2 (by decide +kernel)
def largerC := trial 2 3 5 (by decide +kernel)
def oldScore (q : ℕ) (x : Case 0) := report (plain q) x.val.2 % q

theorem larger_prime :
    Nat.Prime 31 ∧ countLost largerB = countLost largerC ∧
    oldScore 31 largerB = oldScore 31 largerC ∧
    oldScore 26 largerB ≠ oldScore 26 largerC ∧
    oldScore 29 largerB ≠ oldScore 29 largerC ∧
    residue longTable 31 largerB.val.2 ≠ residue longTable 31 largerC.val.2 := by
  decide +kernel

#print axioms tag_iff
#print axioms larger_prime
end SevenCounters

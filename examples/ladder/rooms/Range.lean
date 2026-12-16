import Signed

namespace SevenCounters
open Seven Finset BinarySlices.Ticket CleanPeaches.CorpusReceipt

theorem online (w : Weights) (s : Finset ℕ) :
    signed w s = ∑ x ∈ s, ((w (x%7) : ℤ) - 4) := by
  simp [signed,report,sum_sub_distrib,mul_comm]

def flag {k : ℕ} (x : Case k) : Bool := decide (4*2^(6*k+4)-x.val.2.card = 3)

theorem long_read {k q : ℕ} (big : 26 ≤ q) (x : Case k) :
    largeBin (readScore longTable q 16 k (residue longTable q x.val.2)) = some (who x) := by
  obtain ⟨b,n,⟨lo,hi,answer,_⟩,_,bill⟩ := correct (k:=k) x.property
  rw [decode_debt (bill longTable 16),Int.emod_eq_of_lt lo (hi.trans_le (by exact_mod_cast big))]
  exact answer

theorem short_read {k q : ℕ} (ok : q = 20 ∨ 22 ≤ q) (x : Case k) :
    smallBin (flag x) (readScore shortTable q 6 k (residue shortTable q x.val.2)) =
      some (who x) := by
  obtain ⟨b,n,⟨_,_,_,lo,hi,high,low⟩,len,bill⟩ := correct (k:=k) x.property
  unfold flag
  rw [len,decode_debt (bill shortTable 6)]
  rcases ok with rfl|big
  · exact low
  rw [Int.emod_eq_of_lt lo (hi.trans_le (by exact_mod_cast big))]
  exact high

theorem no_length (k q : ℕ) (big : 26 ≤ q) :
    Decodes (fun _ : Case k => ()) who (fun x => residue longTable q x.val.2) := by
  apply (decodes_iff ..).mpr
  intro x y _ eq
  have a := long_read big x
  rw [eq] at a
  exact Option.some.inj (a.symm.trans (long_read big y))

theorem one_bit (k q : ℕ) (ok : q = 20 ∨ 22 ≤ q) :
    Decodes (flag (k:=k)) who (fun x => residue shortTable q x.val.2) := by
  apply (decodes_iff ..).mpr
  intro x y same eq
  have a := short_read ok x
  rw [eq,same] at a
  exact Option.some.inj (a.symm.trans (short_read ok y))

#print axioms no_length
#print axioms one_bit
end SevenCounters

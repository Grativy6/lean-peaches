import Counter

/-! Store weights shifted upward by four. Subtract the shift in each
addend. Nothing about the actual cut length needs to travel in the
first scheme. In the other scheme send only the bit for a maximal cut. -/
namespace SevenCounters
open Seven BinarySlices.Ticket

def longTable : Weights := fun r => [1,7,1,4,0,0,4][r]?.getD 0
def shortTable : Weights := fun r => [2,9,2,4,5,5,4][r]?.getD 0

def signed (w : Weights) (s : Finset ℕ) : ℤ := (report w s : ℤ) - 4*s.card
def residue (w : Weights) (q : ℕ) (s : Finset ℕ) := signed w s % (q:ℤ)
def debt (w : Weights) (c : ℕ) (i : Model) (b n : ℕ) : ℤ :=
  (points i b n w : ℤ) - 4*((extra i b n).card + 2 : ℤ) + c

def largeBin := bucket [14,15,16,18,19,22,25] [2,3,6,7,9,10,13] [0,1,4,5,8,11]
def smallBin (three : Bool) :=
  if three then bucket [12,15,17,18,19] [1,3,4,5,8] [6,7,9,10,11]
  else bucket [1,12,14,16,17,18,19,21] [0,2,3,4,5,7] [6,8,9,10,11,13]

def good (i : Model) (b n : ℕ) : Prop :=
  let x := debt longTable 16 i b n
  let y := debt shortTable 6 i b n
  let t := decide ((extra i b n).card = 3)
  0 ≤ x ∧ x < 26 ∧ largeBin x.toNat = some i ∧
  0 ≤ y ∧ y < 22 ∧ smallBin t y.toNat = some i ∧ smallBin t (y%20).toNat = some i

instance (i : Model) (b n : ℕ) : Decidable (good i b n) := by
  unfold good
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 25000000 in
theorem table_test : ∀ i : Model, ∀ b : Fin 66, ∀ n : Fin 6,
    (extra i b n).card ≤ 3 → good i b n := by decide +kernel

theorem correct {k : ℕ} {i : Model} {s : Finset ℕ}
    (cut : stretch 3 (row (2^(6*k+4)) i) s) :
    ∃ b n, good i b n ∧
      (4*2^(6*k+4)-s.card = (extra i b n).card) ∧
      ∀ w c, signed w (full (2^(6*k+4))) - signed w s + c = debt w c i b n := by
  obtain ⟨big,per⟩ := standard k
  obtain ⟨b,hb,n,hn,size,len,eq⟩ := transfer_score big per cut
  refine ⟨b,n,table_test i ⟨b,by omega⟩ ⟨n,by omega⟩ size,by omega,?_⟩
  intro w c
  have count : (full (2^(6*k+4))).card = 4*2^(6*k+4)+2 := by simp [full]
  have := eq w
  unfold signed debt
  omega

def readScore (w : Weights) (q c k : ℕ) (z : ℤ) :=
  ((signed w (full (2^(6*k+4))) + c - z) % (q:ℤ)).toNat

theorem decode_debt {w : Weights} {q c k b n : ℕ} {i : Model} {s : Finset ℕ}
    (bill : signed w (full (2^(6*k+4))) - signed w s + c = debt w c i b n) :
    readScore w q c k (residue w q s) = (debt w c i b n % (q:ℤ)).toNat := by
  unfold readScore residue
  rw [←bill,show signed w (full (2^(6*k+4))) - signed w s + c =
      signed w (full (2^(6*k+4))) + c - signed w s by omega]
  rw [Int.sub_emod, Int.emod_emod, ←Int.sub_emod]

end SevenCounters

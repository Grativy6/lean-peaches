import OneVisitor
import CollatzMarks.First158.Verdict
import CleanPeaches.Translation.Permits

/-! The last bit tells us about every permitted competitor by
the deadline, even when the receiver has only a parity prefix.
The reader declines to classify a different pair of classes. -/
namespace OneVisitorProof
open CollatzMarks OneVisitor
open First158 hiding address
open CleanPeaches.CorpusReceipt CleanPeaches.Layer
open private even_stop from CollatzMarks.First158.Bit

theorem prefixBits (m : ℕ) : address m%2^237=index%2^237 := by
  rw [address,Nat.add_mul_mod_self_left]
  decide +kernel

theorem picks (m : ℕ) : address m%2^238=index ↔ m%2=1 := by
  have offset : index=low+2^237*1 := by decide +kernel
  have bound : index<2^238 := by decide +kernel
  conv_lhs => rhs;rw [←Nat.mod_eq_of_lt bound]
  change address m ≡ index [MOD 2^238] ↔ _
  rw [address,offset,show 238=237+1 by decide,pow_succ 2 237]
  constructor
  · intro h
    exact Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos 237).ne' (h.add_left_cancel' low)
  intro h
  exact ((show m ≡ 1 [MOD 2] from h).mul_left' (2^237)).add_left low

theorem answer (m : ℕ) : Side.By (address m) 6 415 ↔ m%2=1 :=
  (First158.choice (prefixBits m)).trans (picks m)

theorem outside (t : ℕ) : by415 t=none ↔ t%2^237≠low := by
  unfold by415;split <;> simp_all

theorem read (t : ℕ) (scope : t%2^237=low) :
    by415 t=some true ↔ Side.By t 6 415 := by
  rw [by415,if_pos scope,Option.some.injEq,decide_eq_true_eq,←answer]
  rw [address,←scope,Nat.mod_add_div]

def record (m : ℕ) := start (address m)%2^249
def eligible (m : ℕ) := Side.By (address m) 6 415
def bit (m : ℕ) := (collatzStep^[415]) (start (address m))%2

theorem same_record (m : ℕ) : record m=record 0 := by
  have a := (Carry.same_iff ..).mp (same_parities (prefixBits m))
  have b := (Carry.same_iff ..).mp (same_parities (prefixBits 0))
  exact a.trans b.symm

theorem same_window (m : ℕ) : Carry.Same 249 (start (address m)) (start (address 0)) :=
  (Carry.same_iff ..).mpr (same_record m)

theorem open_before : OpenAt record (fun _ => ()) eligible 0 := by
  have no : ¬eligible 0 := fun h => (by decide : ¬0%2=1) ((answer 0).mp h)
  have yes : eligible 1 := (answer 1).mpr (by decide)
  exact ⟨fun ok => no (ok 0 rfl rfl),fun bad => bad 1 (same_record 1) rfl yes⟩

theorem recovery (m : ℕ) : eligible m ↔ bit m=0 := by
  have s := (short_class _).mpr (prefixBits m)
  rw [eligible,last s,even_stop s]
  exact Nat.dvd_iff_mod_eq_zero

theorem one_bit : Decodes record eligible bit := by
  apply (decodes_iff ..).mpr
  intro m n _ eq
  apply propext
  rw [recovery,recovery,eq]

theorem unique (m i j p : ℕ) (small : p<start (address m)) (mark : p%12=5)
    (le : i≤415) (paid : Reverse.oddMoves p j≤Reverse.oddMoves (start (address m)) i+6) :
    (collatzStep^[j]) p=(collatzStep^[i]) (start (address m)) ↔
    m%2=1 ∧ p=partner (address m) ∧ i=415 ∧ j=430 := by
  rw [←picks m]
  exact First158.complete (prefixBits m) small mark le paid

#print axioms OneVisitorProof.read
#print axioms OneVisitorProof.open_before
#print axioms OneVisitorProof.one_bit
#print axioms OneVisitorProof.unique

end OneVisitorProof

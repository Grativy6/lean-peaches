import ThirdTrit
import CleanPeaches.Translation.Permits
import CollatzMarks.LocalFloor.Census

/-! Link the small reader to ordinary Collatz and the price test.
A one-bit receipt recovers the local minimum for inputs reading
two modulo nine. A separate replay establishes each actual return. -/
namespace ThirdTritProof
open ThirdTrit CollatzMarks LocalFloor
open CleanPeaches.CorpusReceipt CleanPeaches.Layer
open private odds_next from CollatzMarks.Thin
variable {n t p j : ℕ}

theorem observed (n t : ℕ) :
    observe n t=((shortcut^[t]) n,Thin.odds t n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [observe,ih,Function.iterate_succ_apply',odds_next]
    simp only [shortcut,oddUpdate]
    split <;> simp

theorem ordinary (n t : ℕ) : walk n t=(collatzStep^[t]) n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [walk,ih,Function.iterate_succ_apply',step,collatzStep,Nat.even_iff]

theorem sound (yes : checked n t=some (p,j)) :
    p<n ∧ p%12=5 ∧ (collatzStep^[t+Thin.odds t n]) n=(collatzStep^[j]) p := by
  unfold checked at yes
  rw [observed] at yes
  dsimp only at yes
  split at yes
  · contradiction
  next a b _ =>
    split at yes
    · next good =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj yes)
      exact ⟨good.1,good.2.1,by rw [←ordinary,←ordinary,good.2.2.1,good.2.2.2]⟩
    contradiction

def state (k : ℕ) := observe (number k) 19
def score (k : ℕ) := (state k).2
def residue (k : ℕ) := (state k).1%9
def allowed (k : ℕ) := bar 8 ((state k).1%27) ≤ score k
def mark (k : ℕ) := decide ((state k).1%27=20)

theorem collision : OpenAt score residue allowed 137 := by
  have y : allowed 137 := by unfold allowed;decide +kernel
  have n : ¬allowed 225 := by unfold allowed;decide +kernel
  exact ⟨fun yes => n (yes 225 (by decide +kernel) (by decide +kernel)),
    fun no => no 137 rfl rfl y⟩

abbrev Twos := {k : ℕ // residue k=2}

theorem insufficient : ¬Decodes (fun k : Twos => score k)
    (fun k => allowed k) (fun _ => ()) := by
  intro h
  have eq : allowed 137=allowed 225 :=
    (decodes_iff ..).mp h ⟨137,by decide +kernel⟩ ⟨225,by decide +kernel⟩
      (by decide +kernel) rfl
  exact (by unfold allowed;decide +kernel : ¬allowed 225)
    (eq.mp (by unfold allowed;decide +kernel))

theorem rate (k : Twos) :
    bar 8 ((state k).1%27) = if mark k then 13 else 12 := by
  have h : (state k).1%9=2 := k.property
  have cases : (state k).1%27=2 ∨ (state k).1%27=11 ∨ (state k).1%27=20 := by omega
  unfold mark
  rcases cases with a|a|a <;> rw [a] <;> decide

theorem one_bit : Decodes (fun k : Twos => score k) (fun k => allowed k) (fun k => mark k) := by
  apply (decodes_iff ..).mpr
  intro x y same bit
  unfold allowed
  rw [rate x,rate y,same,bit]

theorem gate (k : ℕ) :
    allowed k ↔ bar 8 (digit 19 (number k)) ≤ Thin.odds 19 (number k) := by
  simp only [allowed,score,state,observed,digit]

theorem progress :
    passes 7 (number 225) ∧ ¬passes 8 (number 225) ∧
    passes 17 (number 137) ∧ ¬passes 18 (number 137) ∧
    checked (number 137) 19=none ∧ checked (number 225) 19=some (908229593,5) ∧
    checked (number 137) 29=some (65625917,3) := by decide +kernel

#print axioms ThirdTritProof.sound
#print axioms ThirdTritProof.collision
#print axioms ThirdTritProof.one_bit
#print axioms ThirdTritProof.progress

end ThirdTritProof

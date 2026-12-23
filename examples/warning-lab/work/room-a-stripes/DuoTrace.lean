import RunCensus
import DeepExamples

noncomputable section
namespace Stripes.Duo
open Stripes.Continue Deep Run

variable {k b y m t e v : ℕ} {xs : List (Note × Note)}

def readTrail (xs : List (Note × Note)) (v t : ℕ) : Verdict :=
  if t < xs.length then .pending else if v=2 then .lost else .divided

/-- A stored trail describes its final verdict and every shorter prefix.
    The right address changes, but the input word stays the same. -/
theorem play (rem : k%8192=b) (lo : addr 10 7 y < 2^(7+m))
    (record : track b (addr 10 7 y) (7+m) v xs) (t : ℕ) :
    watch k 10 7 m y t=readTrail xs v t := by
  induction xs generalizing m y t with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨l,r⟩ := pair
    rw [track,Bool.and_eq_true,Bool.and_eq_true] at record
    obtain ⟨⟨left,right⟩,moves⟩ := record
    have low : addr 10 7 y < 2^(7+m+1) := by rw [pow_succ];omega
    have high : addr 10 7 y+2^(7+m) < 2^(7+m+1) := by rw [pow_succ];omega
    have obs : pairAt k 10 7 m y=(l.deg+1,r.deg+1) := by
      rw [pairAt,indexAt,indexAt,Deep.plus,← Nat.add_assoc,
        Note.sound left low rem,Note.sound right high rem]
    cases t with
    | zero => simp [watch,readTrail]
    | succ t =>
      rw [watch,obs]
      split at moves
      · rename_i first last
        simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at moves
        simp [first,last,readTrail,moves.1,moves.2]
      · rename_i first last
        simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at moves
        simp [first,last,readTrail,moves.1,moves.2]
      · rename_i first last
        rw [Nat.add_assoc 7 m 1] at low moves
        have next := ih low moves t
        simpa [first,last,readTrail] using next
      · rename_i first last
        rw [← Deep.plus,Nat.add_assoc 7 m 1] at high moves
        have next := ih high moves t
        simpa [first,last,readTrail] using next
      · contradiction

theorem stays_done {a d : ℕ} {s : Verdict} (done : watch k a d m y t=s)
    (stop : s ≠ .pending) (le : t ≤ e) : watch k a d m y e=s := by
  induction t generalizing m y e with
  | zero => rw [watch] at done;exact (stop done.symm).elim
  | succ t ih =>
    cases e with
    | zero => omega
    | succ e =>
      rw [watch] at done ⊢
      dsimp only at done ⊢
      split at done
      · rename_i h
        rw [ite_eq_left h]
        exact ih done (by omega)
      rename_i h
      rw [ite_eq_right h]
      split at done
      · rename_i hr
        rw [ite_eq_left hr]
        exact ih done (by omega)
      rename_i hr
      rw [ite_eq_right hr]
      exact done

def path (k t : ℕ) := watch k 10 7 1 1 t

theorem period {l : ℕ} (entry : k%128=59 ∨ k%128=78) (cap : t ≤ 38)
    (same : l%2^(7+2*t)=k%2^(7+2*t)) : path l t=path k t := by
  have tr : Transfer k 10 4 3 7 := ten.mpr entry
  have room := reach_of_lt tr (by unfold baseOrder;omega : baseOrder 7 3+3*(1+t)<2^7)
  exact (initial tr _ rfl).agree room (by
    rw [show widthAt 7 (1+t)=7+2*t by unfold widthAt;omega]
    exact same)

theorem missing (entry : k%128=59 ∨ k%128=78) (loss : path k t=.lost) :
    (Window.Roots.places k).card+2 ≤ k := by
  have tr : Transfer k 10 4 3 7 := ten.mpr entry
  exact (initial tr _ rfl).missing loss

end Stripes.Duo

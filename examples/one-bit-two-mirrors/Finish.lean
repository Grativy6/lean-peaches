import PathProof
import Hints
import Unique
import Reduction
import Three
import Demo

/-!
A walk can change up to five of the designated 446 sites at every step.
The remaining sites may be changed freely, provided every new word is
six-colored and sum-free. No path length limit is assumed.
-/
namespace Mirrors
open MirrorResidue Gate
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem protected_count :
    ((List.range 545).filter (fun j => locked.testBit (j+1))).length = 446 := by
  decide +kernel

def Anchored (d : Nat → Nat) : Prop :=
  ∀ i, 0 < i → i ≤ 545 → locked.testBit i = true → d i = entry i

/-- Nothing is assumed about how d was found, or about its other sites. -/
theorem gap {d : Nat → Nat} (hd : Good d) (sd : Six d)
    (xs : List Nat) (covers : ∀ i, Changed d i → i ∈ xs) (small : xs.length ≤ 5) :
    Anchored d := by
  intro i hi hu hl
  apply Classical.byContradiction
  intro hne
  have di : Changed d i := ⟨hi, hu, hl, hne⟩
  have f : Cover d 0 xs := fun a ha _ => covers a ha
  have known : ∀ p, (ins 0 i).testBit p = true → Changed d p := by
    intro p hp
    simp only [ins, Nat.testBit_or, Nat.zero_testBit, Bool.false_or,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hp
    have e : p = i := by omega
    exact e.symm ▸ di
  obtain ⟨z,hz⟩ := hints i hi hu hl
  have hlow := sound hd sd (remove f i) known hz
  have hcut := smaller xs (covers i di)
  omega

inductive Reach : (Nat → Nat) → Prop where
  | today : Reach entry
  | step {c d : Nat → Nat} : Reach c → Good d → Six d →
      (xs : List Nat) → xs.length ≤ 5 →
      (∀ i, 0 < i → i ≤ 545 → locked.testBit i = true → c i ≠ d i → i ∈ xs) →
      Reach d

theorem invariant_of_walk {d : Nat → Nat} (h : Reach d) :
    Good d ∧ Six d ∧ Anchored d := by
  induction h with
  | today => exact ⟨valid_entry,six_entry,fun _ _ _ _ => rfl⟩
  | @step c d _ hd sd xs small cover ih =>
    refine ⟨hd,sd,gap hd sd xs ?_ small⟩
    rintro i ⟨hi,hu,hl,ne⟩
    exact cover i hi hu hl (fun same => ne (same.symm.trans (ih.2.2 i hi hu hl)))

theorem persistent_breaks {d : Nat → Nat} (h : Reach d) :
    Break d 182 ∧ Break d 207 := by
  obtain ⟨hd,_,a⟩ := invariant_of_walk h
  have u := a 25 (by decide) (by decide) (by decide +kernel)
  have v := a 207 (by decide) (by decide) (by decide +kernel)
  have w := a 364 (by decide) (by decide) (by decide +kernel)
  exact ⟨forced hd, three_sites hd (u.trans v.symm) (u.trans w.symm)⟩

theorem walk_minimum :
    (∃ d, Reach d ∧ AtMostTwo d) ∧ ¬ ∃ d, Reach d ∧ AtMostOne d := by
  refine ⟨⟨entry, Reach.today, two_suffice⟩, ?_⟩
  rintro ⟨d,r,h⟩
  obtain ⟨a,b⟩ := persistent_breaks r
  have := h _ _ a b
  omega

/-- Even infinitely many possible messages cannot help if every
selected outcome still has to be obtainable by a finite legal walk. -/
theorem walk_advice {Msg : Type} (choose : Msg → Nat → Nat)
    (legal : ∀ m, Reach (choose m)) (m : Msg) : ¬ AtMostOne (choose m) :=
  fun one => walk_minimum.2 ⟨choose m,legal m,one⟩

end Mirrors

#print axioms Mirrors.valid_entry
#print axioms Mirrors.fixed_prefix_minimum
#print axioms Mirrors.unique_completion
#print axioms Mirrors.global_reduction
#print axioms Mirrors.projected_eligible_iff
#print axioms MirrorResidue.orientation_recovery_iff
#print axioms MirrorResidue.two_implies_one
#print axioms MirrorResidue.example23
#print axioms Mirrors.Gate.sound
#print axioms Mirrors.protected_count
#print axioms Mirrors.persistent_breaks
#print axioms Mirrors.walk_minimum

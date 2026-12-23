import BundleSound
import RepeatConsequences
import BundleRows8

noncomputable section
namespace Stripes.Longest
open Stripes.Bundle Stripes.Tree Window.Roots Finset

def whole (k : ℕ) (s : Cover) : Bool :=
  Stripes.Bundle.valid k 0 0 s && decide ((tally 0 0 s).2=(tally 0 0 s).1+1)

def verify (k : ℕ) : List Cover → Bool
  | [] => true
  | t :: rest => whole k t && verify (k+1) rest

theorem whole_count {k : ℕ} {s : Cover} (test : whole k s) : (places k).card=k := by
  rw [whole,Bool.and_eq_true,decide_eq_true_eq] at test
  have count := certified_cover test.1 (by decide)
  have total : tags k 0 0=range (k+1) := by simp [tags,Nat.mod_one]
  rw [total,card_range,test.2] at count
  apply (Density.root_cap _).antisymm
  rw [census_eq]
  have less : (actual k 0 0).card ≤ (points (segment k k)).card := card_le_card (filter_subset _ _)
  omega

theorem for_length {a : ℕ} {xs : List Cover} (ok : verify a xs) :
    ∀ i < xs.length, (places (a+i)).card=a+i := by
  induction xs generalizing a with
  | nil => simp
  | cons t tail ih =>
    rw [verify,Bool.and_eq_true] at ok
    rw [List.length_cons]
    intro i lo
    cases i with
    | zero => exact whole_count ok.1
    | succ j =>
      rw [show a+j.succ=a+1+j by omega]
      exact ih ok.2 j (by omega)

theorem all_positions {a : ℕ} {xs : List Cover} (ok : verify a xs) (n : xs.length=44) :
    Slide.fullBlock a := by
  intro i hi
  exact for_length ok i (by omega)

/-- Use the same 44 trees as the original census replay without
    importing the larger tree collection. -/
theorem first_block : Slide.fullBlock 6063 := by
  intro j low
  obtain ⟨z,checkedRow⟩ := batch6063 (6063+j) (by omega) (by omega)
  have bound := lower_count checkedRow
  have none : charge (6063+j)=0 := by rw [charge,ite_eq_right (by omega)]
  rw [none,add_zero] at bound
  exact (Density.root_cap _).antisymm bound

end Stripes.Longest

import Schedule
import ThreeTargets

/-! The same optimal question recovers both compulsory primes. -/
namespace PrimeWorkshop.Handle
open Frontier

def choices : Finset Roster := names.toFinset.image fun p => insert p nine.toFinset

theorem count : choices.card = 23 ∧ ∀ D ∈ choices, D.card = 10 := by decide +kernel

theorem at_four (D : Roster) : best 4566 4 D ↔ D ∈ choices := by
  constructor
  · intro h
    obtain ⟨p,hp,e⟩ := only4 h.1 ((h.2 _ stable_five.1.1).trans (by decide))
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,e.symm⟩
  intro mem
  have size := count.2 _ mem
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨atFour p (List.mem_toFinset.mp hp),fun _ h => size.le.trans (low h)⟩

theorem at_three (D : Roster) : best 4566 3 D ↔ D = six 13 ∨ D = six 4561 := by
  constructor
  · intro h
    exact only3 h.1 ((h.2 _ left).trans (by decide))
  rintro (rfl|rfl)
  · exact ⟨left,fun _ h => (show (six 13).card = cost 3 by decide).le.trans (low h)⟩
  exact ⟨right,fun _ h => (show (six 4561).card = cost 3 by decide).le.trans (low h)⟩

theorem at_two (D : Roster) : best 4566 2 D ↔ D = three := by
  constructor
  · intro h
    exact only2 h.1 ((h.2 _ atTwo).trans (by decide))
  rintro rfl
  exact ⟨atTwo,fun _ h => (show three.card = cost 2 by decide).le.trans (low h)⟩

theorem seven_returns {A B D : Roster} (a : best 4566 2 A)
    (b : best 4566 3 B) (d : serves 4566 4 D) : 7 ∈ A ∧ 7 ∉ B ∧ 7 ∈ D := by
  rw [(at_two _).mp a]
  refine ⟨by decide,?_,force4 d (by decide)⟩
  rcases (at_three _).mp b with l|r
  · rw [l];decide
  rw [r];decide

/-- Among all 23 earlier winners, a single additional panel identifies
exactly the one that works at the next allowance. -/
theorem one_panel {D : Roster} (h : best 4566 4 D) :
    (∃ p ∈ D, Nat.Prime p ∧ p ∣ value 4566 (6::large)) ↔ best 4566 5 D := by
  rw [at_five,show value 4566 (6::large) = 4561 by rw [actual];decide +kernel]
  constructor
  · rintro ⟨p,mem,pr,d⟩
    have eq := (long.1.dvd_iff_eq pr.ne_one).mp d
    have inD : 4561 ∈ D := eq.symm ▸ mem
    exact (Finset.eq_of_subset_of_card_le (show ten ⊆ D from Finset.insert_subset inD (force4 h.1))
      ((h.2 _ stable_five.1.1))).symm
  rintro rfl
  exact ⟨4561,by decide,long.1,dvd_refl _⟩

set_option maxRecDepth 16000

noncomputable def example118 : Case :=
  ⟨118,113,value 118 small,short,by rw [actual118.1];decide +kernel⟩
noncomputable def example4566 : Case :=
  ⟨4566,4561,value 4566 large,long,by rw [actual4566.1];decide +kernel⟩

theorem one_address :
    gap example118 = 5 ∧ gap example4566 = 5 ∧ ask example118 = 6 ∧ ask example4566 = 6 ∧
    prior example118 = 1 ∧ prior example4566 = 1 ∧
    current example118 = 113 ∧ current example4566 = 4561 :=
  by
    simp only [gap,ask,prior,current,example118,example4566,show 118-113=5 from rfl,
      show 5+1=6 from rfl,true_and]
    exact ⟨actual118.2.1,actual4566.2.2.2.2.1,actual118.2.2,actual4566.2.2.2.2.2⟩

#print axioms at_four
#print axioms seven_returns
#print axioms one_panel
#print axioms one_address

end PrimeWorkshop.Handle

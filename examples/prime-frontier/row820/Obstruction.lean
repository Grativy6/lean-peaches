import Witness
import Upper

namespace PrimeWorkshop.Growth

/-! Each pair is an inside panel and the possible prime divisors of
its gcd. The checks below only need the direction from gcd to list. -/

def threeTests : List Witness := [
  ([1,20],[41]),
  ([1,4,82],[5]),
  ([1,10,82],[2]),
  ([2,20,287],[3,7]),
  ([2,20,82],[7,13]),
  ([4,82,130],[7,19,409]),
  ([4,40,82],[7,43,409]),
  ([10,260,410],[7,19,163,271,811]),
  ([4,15,410],[3,13,19,43]),
  ([15,82,260],[17,19,29,101,163,269,271,409,809,811]),
  ([7,20,287],[3,37,43,163,409]),
  ([4,15,82],[13,19,43,409]),
  ([20,344,410],[3,13,23,73,89,163,269,271,809,811]),
  ([15,260,328],[3,17,19,29,101,269,271,409,809,811]),
  ([4,15,41],[3,13,43,409]),
  ([7,20,82],[13,37,43,163,409]),
  ([10,36,410],[13,19,43,163,271,811]),
  ([15,260,410],[3,19,163,269,271,809,811])]

def fourTests : List Witness := [
  ([1,20],[41]),
  ([1,4,82],[5]),
  ([1,10,82],[2]),
  ([4,10,78,410],[43]),
  ([2,4,10,287],[7]),
  ([2,4,15,82],[13]),
  ([4,40,82,344],[409]),
  ([2,4,15,287],[3]),
  ([7,10,260,410],[19,163]),
  ([20,91,344,410],[23,73,163,269,271,809,811])]

def sixChoices := last.image fun p => insert p core

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem trueThree : ∀ r ∈ threeTests, genuine 820 3 r := by
  unfold genuine legal PrimeRoutes.valid
  decide +kernel

theorem trueFour : ∀ r ∈ fourTests, genuine 820 4 r := by
  unfold genuine legal PrimeRoutes.valid
  decide +kernel

theorem size_six {D : Finset ℕ} (h : D ∈ sixChoices) : D.card = 6 := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
  exact sizes.2 p hp

theorem three {D : Finset ℕ} (h : D.card ≤ 6) : serves 820 3 D ↔ D ∈ sixChoices := by
  constructor
  · intro ok
    have check := classify threeTests (fun X => decide (X ∈ sixChoices)) trueThree
      (by decide +kernel) (fun _ a => size_six (of_decide_eq_true a)) ok h
    exact of_decide_eq_true check
  intro mem
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
  exact upper_three p hp

theorem four {D : Finset ℕ} (h : D.card ≤ 9) : serves 820 4 D ↔ D = nine := by
  constructor
  · intro ok
    have check := classify fourTests (fun X => decide (X = nine)) trueFour
      (by decide +kernel) (fun X a => by
        have eq : X=nine := of_decide_eq_true a
        rw [eq,sizes.1]) ok h
    exact of_decide_eq_true check
  rintro rfl
  exact upper_four

theorem lower_three {D : Finset ℕ} (ok : serves 820 3 D) : 6 ≤ D.card := by
  by_contra! low
  exact low.ne (size_six ((three low.le).mp ok))

theorem lower_four {D : Finset ℕ} (ok : serves 820 4 D) : 9 ≤ D.card := by
  by_contra! low
  have e := (four low.le).mp ok
  rw [e,sizes.1] at low
  omega

theorem no_inclusion {C D : Finset ℕ} (ok : serves 820 3 C)
    (low : C.card ≤ 6) (ok' : serves 820 4 D) (low' : D.card ≤ 9) :
    ¬ C ⊆ D := by
  have eq := (four low').mp ok'
  rw [eq]
  have incompatible : ∀ R ∈ sixChoices, ¬ R ⊆ nine := by decide +kernel
  exact incompatible C ((three low).mp ok)

#print axioms three
#print axioms four
#print axioms no_inclusion

end PrimeWorkshop.Growth

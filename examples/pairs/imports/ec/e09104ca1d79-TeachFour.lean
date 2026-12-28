import SixQuestions

namespace ColumnPrice
open PrimeWorkshop.Frontier

def threeCards : Batch := [[410,260,15],[328,260,15],[82,20,344]]
def threeStock := [15,20,82,260,328,344,410]
def fourCards : Batch := [[15,260,41],[15,260,82],[15,260,164],[15,260,410]]
def fourStock := [15,41,82,164,260,410]
theorem fast (I : List ℕ) : value 820 I = PrimeWorkshop.Growth.panel 820 I :=
  (PrimeWorkshop.Growth.meaning 820 I).symm
def crossed (W : Batch) (p : ℕ) := ∀ I ∈ W, p ∣ PrimeWorkshop.Growth.panel 820 I

theorem cert {W : Batch} {S : List ℕ} (hits : ∀ I ∈ W, lesson I)
    (exactly : uses W S) (at15 : 15 ∈ S)
    (small : ∀ p ∈ primes, crossed W p ↔ p ∈ four) : teaches W S := by
  refine ⟨hits,?_,exactly⟩
  intro p pr
  by_cases le : p≤820
  · simpa only [crossed,fast] using small p ((prime_mem p).mpr ⟨pr,le⟩)
  constructor
  · intro d
    obtain ⟨I,h,m⟩ := (exactly 15).mp at15
    exact (le (bound pr (by decide : 15 ≤ 820) ((common ..).mp (d I h) 15 m))).elim
  · intro e
    have a := (by decide : ∀ p ∈ four, p≤820) p e
    contradiction

set_option maxHeartbeats 42000000
set_option maxRecDepth 14000
theorem first : teaches threeCards threeStock := by
  apply cert
  · unfold lesson valid inside
    simp only [fast]
    decide +kernel
  · intro i
    simp [threeStock,threeCards]; tauto
  · decide
  · unfold crossed;decide +kernel

theorem second : teaches fourCards fourStock := by
  apply cert
  · unfold lesson valid inside
    simp only [fast]
    decide +kernel
  · intro i
    simp [fourStock,fourCards];tauto
  · decide
  · unfold crossed;decide +kernel

theorem optimum (e u : ℕ) : feasible e u ↔
    3 ≤ e ∧ 6 ≤ u ∧ (4 ≤ e ∨ 7 ≤ u) := by
  constructor
  · rintro ⟨W,S,x,y,z⟩
    have := prices z
    omega
  · rintro ⟨a,b,h|h⟩
    · exact ⟨fourCards,fourStock,h,b,second⟩
    · exact ⟨threeCards,threeStock,a,h,first⟩

theorem candidates (p : ℕ) :
    (p.Prime ∧ serves 820 3 (insert p core.toFinset)) ↔ p ∈ four := by
  constructor
  · rintro ⟨pr,srv⟩
    apply (first.2.1 p pr).mp
    intro I h
    obtain ⟨v,g,m⟩ := first.1 I h
    obtain ⟨r,rh,_,d⟩ := srv _ v g
    have eq := (Finset.mem_insert.mp rh).resolve_right fun u => m _ (List.mem_toFinset.mp u) d
    exact eq ▸ d
  · intro h
    refine ⟨(by decide +kernel : ∀ q ∈ four, Nat.Prime q) p h,?_⟩
    rw [same_question,show core.toFinset = PrimeWorkshop.Growth.core by decide]
    apply PrimeWorkshop.Growth.upper_three
    simpa [four,PrimeWorkshop.Growth.last] using h

end ColumnPrice

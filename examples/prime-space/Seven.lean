import FlatPrice
import Witness

/-! Six fixed tests force five labels and a choice of one of seven.
Appending column 6 to the sixth test leaves just 113. -/
namespace PrimeWorkshop.FlatExample

open Growth
open Frontier (best flat_price)

def base : Finset ℕ := {2,3,13,23,59}
def answers : Finset ℕ := {37,97,101,103,107,109,113}
def seven := answers.image fun p => insert p base
def finalList := insert 113 base

def questions : List Witness :=
  [([1,59],[2]),([2,1],[59]),([59,2,13],[3]),([59,9,2],[13]),([59,27,4],[23]),
   ([59,27,48],[37,97,101,103,107,109,113])]

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem sixth :
    panel 118 [59,27,48] = 37*97*101*103*107*109*113 ∧
    panel 118 [59,27,48,6] = 113 := by decide +kernel

theorem tests : ∀ r ∈ questions, genuine 118 3 r := by
  unfold genuine legal PrimeRoutes.valid
  decide +kernel

theorem count : seven.card = 7 ∧ ∀ D ∈ seven, D.card = 6 := by
  decide +kernel

def order (p : ℕ) := [59,2,3,13,23,p]

theorem upper {D : Finset ℕ} (h : D ∈ seven) : serves 118 3 D := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
  have all : ∀ p ∈ answers, insert p base = (order p).toFinset ∧
      PrimeRoutes.valid (order p).toFinset ∧ scan 118 (order p) 3 0 = true := by
    unfold PrimeRoutes.valid
    decide +kernel
  obtain ⟨eq,pr,good⟩ := all p hp
  rw [eq]
  exact works pr good

theorem fourth : serves 118 4 finalList := by
  rw [show finalList = (order 113).toFinset by decide +kernel]
  exact works (by unfold PrimeRoutes.valid;decide +kernel) (by decide +kernel)

theorem recognize {D : Finset ℕ} (ok : serves 118 3 D) (le : D.card ≤ 6) : D ∈ seven := by
  exact of_decide_eq_true (classify questions (fun X => decide (X ∈ seven)) tests
    (by decide +kernel) (fun X e => count.2 _ (of_decide_eq_true e)) ok le)

theorem same (k : ℕ) (D : Finset ℕ) : Frontier.serves 118 k D ↔ serves 118 k D := by
  simp only [Frontier.serves,Frontier.valid,Frontier.inside,Frontier.value,serves,legal,meaning]

theorem lower {D : Finset ℕ} (ok : serves 118 3 D) : 6 ≤ D.card := by
  by_contra! lt
  exact lt.ne (count.2 _ (recognize ok lt.le))

theorem earlier (D : Finset ℕ) : best 118 3 D ↔ D ∈ seven := by
  constructor
  · intro h
    have f : finalList ∈ seven := by decide +kernel
    exact recognize ((same ..).mp h.1)
      ((h.2 _ ((same ..).mpr (upper f))).trans_eq (count.2 _ f))
  intro h
  exact ⟨(same ..).mpr (upper h),fun _ ok => (count.2 D h).le.trans (lower ((same ..).mp ok))⟩

theorem still_six : best 118 4 finalList ∧ finalList.card = 6 := by
  have f : finalList ∈ seven := by decide +kernel
  exact ⟨⟨(same ..).mpr fourth,fun D ok => ((earlier _).mpr f).2 D
    (fun I hi => ok I ⟨hi.1.trans (by decide),hi.2⟩)⟩,count.2 _ f⟩

theorem later (D : Finset ℕ) : best 118 4 D ↔ D = finalList := by
  have unique := flat_price (by decide : 2 ≤ 118)
    ((earlier finalList).mpr (by decide +kernel)) still_six.1 rfl
  exact ⟨fun h => unique.unique h still_six.1,fun h => h.symm ▸ still_six.1⟩

#print axioms earlier
#print axioms later

end PrimeWorkshop.FlatExample

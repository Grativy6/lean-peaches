import SevenEighths
import StripeLower

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open Reflection
open Window.Roots (places)
open scoped Classical
variable {x z : ℕ}

def seven (W x z : ℕ) := extensions 83 W x \ extensions 83 (W+3) z

theorem seven_card (cap : W+3 ≤ 83) (low : z < 2^(W+3)) (same : z%2^W=x) :
    (seven W x z).card=7*2^(83-(W+3)) := by
  have one : x < 2^W := same ▸ Nat.mod_lt z (Nat.two_pow_pos _)
  have sub : extensions 83 (W+3) z ⊆ extensions 83 W x := by
    intro i hi
    obtain ⟨lt,rem⟩ := mem_filter.mp hi
    have copy : i%2^W=x := by
      rw [← Nat.mod_mod_of_dvd i (pow_dvd_pow 2 (Nat.le_add_right W 3)),rem,same]
    exact mem_filter.mpr ⟨lt,copy⟩
  rw [seven,card_sdiff_of_subset sub,extension_count one (by omega),
    extension_count low cap,show 83-W=83-(W+3)+3 by omega,pow_add]
  omega

theorem seven_iff (cap : W+3 ≤ 83) :
    k%2^83 ∈ seven W x z ↔ k%2^W=x ∧ k%2^(W+3)≠z := by
  have bound := Nat.mod_lt k (Nat.two_pow_pos 83)
  simp only [seven,extensions,mem_sdiff,mem_filter,mem_range,and_iff_right bound,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 cap),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : W ≤ 83))]

theorem pays_somewhere (low : 138 < 2^D)
    (price : loss (cleared k) 138 D + loss (cleared k) (138+2^D) (D+1)=2) :
    (places k).card+2 ≤ k := by
  have split := loss_zero_or_two_le (cleared k) 138 D
  have first : loss (cleared k) 138 D=0 ∨ loss (cleared k) 138 D=2 := by
    unfold loss at *
    omega
  rcases first with zero|drop
  · apply Run.local_cost (by rw [pow_succ];omega : 138+2^D < 2^(D+1))
    omega
  exact Run.local_cost low drop

def evenExtra := seven 74 evenX evenX
def oddExtra := seven 72 1745151667409802762299 30079350564627674044475

def NewWords (x : ℕ) (S : Finset ℕ) :=
  ∀ k, k%2^83 ∈ S → k%128=x ∧ watch k 10 7 1 1 38=.divided ∧ (places k).card+2 ≤ k

theorem even_gain : NewWords 78 evenExtra ∧ evenExtra.card=448 := by
  refine ⟨?_,seven_card (by decide) (by decide) (by decide)⟩
  intro k h
  have ok := (seven_iff (by decide : 74+3 ≤ 83)).mp h
  have hit := even_total k
  rw [ite_eq_left ok] at hit
  have low : k%2^19=518222 := by unfold evenX at ok;omega
  obtain ⟨b,eq⟩ := stops_early low
  refine ⟨by omega,?_,pays_somewhere (by decide) hit⟩
  have r := early_budget (by decide : 6 ≤ 7)
  rw [show 38=6-1+33 by decide,along_left b r,watch]
  simp [eq]

theorem odd_gain : NewWords 59 oddExtra ∧ oddExtra.card=1792 := by
  refine ⟨?_,seven_card (by decide) (by decide) (by decide)⟩
  intro k h
  have ok := (seven_iff (by decide : 72+3 ≤ 83)).mp h
  have hit := odd_total k
  rw [ite_eq_left ok] at hit
  exact ⟨by omega,odd_separation (by omega) 36,pays_somewhere (by decide) hit⟩

end Stripes.Reentry

import Every

/-! A short upper proof at five columns. Following Room B's counter idea,
add 271 to the five labels 3, 19, 43, 163 and 409 and condition on 811. -/
namespace PrimeWorkshop.Growth
open Finset

def counters : Finset ℕ := {3,19,43,163,271,409}

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem local_bound : ∀ c ∈ columns 820, 811 ∣ c →
    (counters.filter fun p => ¬p ∣ c).card ≤ 1 := by
  decide +kernel

theorem six_left (I : List ℕ) (h : legal 820 5 I) (alive : 811 ∣ panel 820 I) :
    ∃ p ∈ counters, p ∣ panel 820 I := by
  by_contra! none
  have lost (p : ℕ) (hp : p ∈ counters) : ∃ i ∈ I, ¬p ∣ entry 820 i := by
    have e := none p hp
    rw [common] at e
    push Not at e
    exact e
  choose! f mem miss using lost
  have inj : Set.InjOn f ↑counters := by
    intro p hp q hq eq
    have good := (common ..).mp alive (f p) (mem p hp)
    have one := local_bound _ (inside _ _ (h.2 _ (mem p hp))) good
    exact card_le_one_iff.mp one (mem_filter.mpr ⟨hp,miss p hp⟩)
      (mem_filter.mpr ⟨hq,by rw [eq];exact miss q hq⟩)
  have sub : counters.image f ⊆ I.toFinset := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr (mem p hp)
  have le := (card_le_card sub).trans (I.toFinset_card_le.trans h.1)
  rw [card_image_of_injOn inj,show counters.card=6 by decide] at le
  omega

theorem upper_five : serves 820 5 eleven := by
  intro I h non
  obtain ⟨p,hp,pr,d⟩ := always 5 I h non
  rcases mem_insert.mp hp with rfl|e
  · obtain ⟨q,mem,dv⟩ := six_left I h d
    have ok : ∀ r ∈ counters, r ∈ eleven ∧ Nat.Prime r := by decide +kernel
    exact ⟨q,(ok q mem).1,(ok q mem).2,dv⟩
  exact ⟨p,e,pr,d⟩

#print axioms local_bound
#print axioms six_left
#print axioms upper_five

end PrimeWorkshop.Growth

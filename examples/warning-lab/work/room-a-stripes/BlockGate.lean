import BlockRows
import BlockProof
import EveryInterval

namespace Stripes.Longest
open Intervals Slide Window.Roots Window.Settling

variable {s r : ℕ}

theorem first_gate (h : fullBlock s) : s%128=47 := by
  obtain ⟨lo,hi,six⟩ := distance (s%128) (Nat.mod_lt _ (by decide))
  let k := Intervals.next (s%128)+128*(s/128)
  have rem : k%128=Intervals.next (s%128)%128 := Nat.add_mul_mod_self_left _ _ _
  have paid : loss (cleared k) 10 7=2 := by
    rw [first_loss,← Nat.mod_mod_of_dvd k (by decide : 32 ∣ 128),rem]
    rcases six with e|e|e|e|e|e|e <;> rw [e] <;> decide
  rw [cleared_loss] at paid
  have bound : (places k).card+2 ≤ k :=
    places_of_gap (paid.ge.trans (loss_le _ (by decide : 10 < 2^7)))
  have eq : s=s%128+128*(s/128) := (Nat.mod_add_div _ _).symm
  have step : s ≤ k := by unfold k;omega
  have edge : s+44 ≤ k := by
    by_contra! stop
    have full := h (k-s) (by omega)
    rw [Nat.add_sub_of_le step] at full
    omega
  have need : s%128+44 ≤ Intervals.next (s%128) := by unfold k at edge;omega
  unfold Intervals.next at need
  split_ifs at need <;> omega

theorem two_protected (h : fullBlock s) {e : ℕ} (rem : r ≡ s [MOD 2^e]) :
    ¬reject e r=true := by
  intro bad
  have lose := rejected bad rem
  rw [h 12 (by decide),h 31 (by decide)] at lose
  omega

theorem lower (h : fullBlock s) :
    0 < firstAt (s%16384) ∧ firstAt (s%16384) ≤ s := by
  have gate := first_gate h
  let i : Fin 128 := ⟨s%16384/128,by omega⟩
  have shape : 47+128*i.val=s%16384 := by dsimp [i];omega
  have first := remaining i
  have prior := minimum_test i
  dsimp only at first prior
  rw [shape] at first prior
  have same : (s%16384) ≡ s [MOD 2^14] := by
    rw [Nat.ModEq,show 2^14=16384 by decide,Nat.mod_mod]
  refine ⟨first.resolve_right (two_protected h same),?_⟩
  by_cases far : 14*16384 ≤ s
  · exact prior.1.trans far
  have test := prior.2 ⟨s/16384,by omega⟩
  dsimp only at test
  rw [Nat.mod_add_div] at test
  exact test.resolve_right (two_protected h (Nat.ModEq.refl _))

theorem none_earlier (h : fullBlock s) : 6063 ≤ s := by
  have := lower h
  unfold firstAt at this
  split_ifs at this <;> omega

theorem earliest :
    fullBlock 6063 ∧ (∀ s, fullBlock s → 6063 ≤ s) ∧
      ∀ s, ∃ k, s ≤ k ∧ k < s+45 ∧ (places k).card+2 ≤ k :=
  ⟨first_block,fun _ h => none_earlier h, every_forty_five⟩

end Stripes.Longest

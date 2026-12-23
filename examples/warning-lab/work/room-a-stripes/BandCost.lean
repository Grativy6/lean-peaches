import BandControl

namespace Stripes.Binary
open Finset

/-- Every interval in this list is taken at a permitted width and
    begins after all the digit positions in earlier intervals. -/
def apartAt (last floor : ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest =>
      decide (64 ≤ m ∧ m ≤ last ∧ floor ≤ bandLo m ∧ bandLo m < bandHi m) &&
        apartAt last (bandHi m) rest

variable {last x floor : ℕ} {D : Finset ℕ} {T : List ℕ}

theorem apart_cost (ok : apartAt last floor T = true)
    (good : ∀ m, 64 ≤ m → m ≤ last → floor ≤ bandLo m → mixed x m D) :
    2*T.length ≤ D.card := by
  induction T generalizing floor D with
  | nil => simp
  | cons m rest ih =>
    simp only [apartAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨late,cap,above,hit⟩,tail⟩ := ok
    obtain ⟨j,jd,_,jp,zero⟩ := good m late cap above false
    obtain ⟨k,kd,_,kp,one⟩ := good m late cap above true
    have diff : k ≠ j := by intro eq;rw [eq,zero] at one;contradiction
    have keep : k ∈ D.erase j := mem_erase.mpr ⟨diff,kd⟩
    have left : 2*rest.length ≤ ((D.erase j).erase k).card := by
      apply ih tail
      intro n start fit old c
      obtain ⟨i,mem,inside,high,val⟩ := good n start fit (by omega) c
      exact ⟨i,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem⟩⟩,inside,high,val⟩
    have pos := card_pos.mpr (show (D.erase j).Nonempty from ⟨k,keep⟩)
    rw [card_erase_of_mem jd] at pos
    rw [card_erase_of_mem keep,card_erase_of_mem jd] at left
    rw [List.length_cons]
    omega

theorem checked_apart : apartAt lastWidth 0 disjointWidths = true := by decide +kernel

/-- Even a selection of unrelated, nonadjacent digits must pay twice
    in each of the 32 disjoint windows. This is specific to mixed. -/
theorem minimum_bits (good : ∀ m, 64 ≤ m → m ≤ lastWidth → mixed x m D) :
    64 ≤ D.card := by
  have cost := apart_cost (x:=x) (D:=D) checked_apart (fun m lo hi _ => good m lo hi)
  rwa [show 2*disjointWidths.length=64 by decide] at cost

theorem exact_bits : (slots route).card=64 := by
  have upper := slot_count route
  have low := minimum_bits (fun _ lo hi => plan_sound checked_plan lo hi)
  rw [show 2*route.length=64 by decide] at upper
  exact upper.antisymm low

end Stripes.Binary

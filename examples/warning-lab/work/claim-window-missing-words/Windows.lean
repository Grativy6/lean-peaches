import Loose

namespace Window.Missing
open Finset Window.K Window.Warning Window.Samples Window.Roots Window.Settling

variable {k L U d N p b w r : ℕ}

theorem regions (base : (support k b d N).card=r)
    (last : (support k w d N).card=r)
    (next : r<(support k (w+1) d N).card)
    (le : b≤L) :
    (support k L d N).card=r ↔ L≤w := by
  constructor
  · intro e
    by_contra! overrun
    have := next.trans_le (grows_width overrun k d N)
    omega
  · intro top
    have a := grows_width le k d N
    have z := grows_width top k d N
    omega

theorem count14_iff (lo : 5≤L) (d N : ℕ) :
    (support 14 L d N).card=12 ↔ 12≤d ∧ L≤d-1 := by
  by_cases h : 12≤d
  · rw [and_iff_right h]
    exact regions ((drop14 _ _).mpr h) (at_maximum14 h N) (after14 h N) lo
  exact iff_of_false (weak14 lo (by omega) N).ne' (by omega)

theorem count46_iff (lo : 9≤L) (d N : ℕ) :
    (support 46 L d N).card=44 ↔ 11≤d ∧ L≤end46 d := by
  by_cases h : 11≤d
  · rw [and_iff_right h]
    exact regions ((drop46 _ _).mpr h) (frontier46 h N).1 (frontier46 h N).2 lo
  exact iff_of_false (weak46 lo (by omega) N).ne' (by omega)

theorem more_addresses (wide : L≤U) (h : 0<k) :
    (locations k L).card≤(locations k U).card := by
  let D := max (cost k L) (cost k U)
  rw [←stabilize h (show cost k L≤D from le_max_left _ _) 0,
      ←stabilize h (show cost k U≤D from le_max_right _ _) 0]
  exact grows_width wide k D 0

theorem stable_count (hk : 0<k) (small : b≤L)
    (permanent : ∀ d, p≤d → (support k b d 0).card=r)
    (high : (places k).card≤r) :
    (locations k L).card=r ∧ (places k).card=r := by
  have e := permanent (max p (cost k b)) (le_max_left _ _)
  rw [stabilize hk (le_max_right _ _)] at e
  have h := more_addresses small hk
  have z : (locations k L).card≤(places k).card := card_image_le
  omega

theorem roots14 (le : 5≤L) :
    (locations 14 L).card=12 ∧ (places 14).card=12 := by
  have upper := Stripes.table_bound (by decide +kernel : Stripes.covered 14)
  exact stable_count (by decide) le (p:=12) (fun d lo => (drop14 d 0).mpr lo) (by omega)

theorem roots46 (le : 9≤L) :
    (locations 46 L).card=44 ∧ (places 46).card=44 := by
  have upper := Stripes.table_bound (by decide +kernel : Stripes.covered 46)
  exact stable_count (by decide) le (p:=11) (fun d lo => (drop46 d 0).mpr lo) (by omega)

end Window.Missing

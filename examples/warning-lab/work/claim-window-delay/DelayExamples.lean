import HitTransfer
import ThreeRows

namespace Window.Delay
open Window.Narrow Window.Warning

theorem trapped :
    branches 3 3=[2,7] ∧ delay 3 3 2=1 ∧ delay 3 3 7=2 ∧
    hidden 3 3=[7] ∧ spent 3 3=3 ∧ 23∈band 3 4 := by decide +kernel

theorem trap_next :
    ¬Extra 15 3 ∧ Extra 23 3 ∧ 7∈branches 3 4 := by
  refine ⟨fun yes => ?_,(three_iff _).mpr (.inr rfl),by decide +kernel⟩
  exact not_hidden (by decide : 0<3) yes (by decide : 2^3≤15) (by decide)
    (by rw [trapped.2.2.2.1];decide)

theorem rescued :
    ask 3 []=[23] ∧ winners 3 []=[7,23] ∧ readFlags 3 [] (fun _ => false)=[7] := by
  decide +kernel

theorem early_tie :
    delay 5 2 3=2 ∧ spent 5 2=5 ∧ shortlist 5=[] ∧ winners 5 []=[11] := by
  decide +kernel

-- A positive degree can be an overestimate. Both children lose
-- their degree here, and even the parent has constant depth.
theorem empty_pair :
    weight 46 7 10=2 ∧ weight 46 8 10=0 ∧ weight 46 8 138=0 ∧
    firstAt 46 7 10 2=none := by decide +kernel

theorem silent :
    10∈branches 46 7 ∧ ¬Mixed 46 7 10 ∧ drop 46 7 10=2 := by
  obtain ⟨a,b,c,n⟩ := empty_pair
  rw [weight_eq] at a b c
  refine ⟨(branches_iff (by decide : 0<46) _ _).mpr ⟨by decide,by omega⟩,?_,?_⟩
  · rw [mixed_iff (by decide : 10<2^7),a]
    exact not_not.mpr ((none_iff _ _ _ _).mp n)
  · have h := conservation 46 7 10
    rw [show 10+2^7=138 by decide, show 7+1=8 by decide,b,c,a] at h
    omega

theorem permanent_46 (d : ℕ) (late : 8≤d) : available 46 d≤44 := by
  have h := single_drop (k:=46) (by decide : 10<2^7) silent.2.2
  change available 46 8 + 2 ≤ available 46 7 at h
  have := at_most 46 7
  have := decreasing 46 late
  omega

theorem late_46 (s : Finset ℕ)
    (hits : ∀ n∈s, Window.Roots.bound 46≤n.log2 ∧ Extra n 46) :
    s.card≤44 := (late (by decide) 8 s hits).trans (permanent_46 _ le_rfl)

theorem factors17 :
    (pairList 12252240).length=480 ∧ (remains 17 [] 12252240).length=451 := by
  decide +kernel

theorem original_count (n : ℕ) :
    (17<n ∧ ∃ b : ℕ, (∑ j ∈ Finset.range 18, n.choose j)=2^b) ↔ n=35 := by
  rw [←via_tree,power_iff,Window.Narrow.ordinary]

end Window.Delay

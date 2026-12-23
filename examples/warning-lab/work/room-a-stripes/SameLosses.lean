import ParityCopies
import RepeatConsequences

noncomputable section
namespace Stripes.Mass
open Finset Slide Phase Density Frequency Flow Moments Filter Topology Window.Roots
open Window.Settling (cleared)
open scoped Classical

variable {k b m d a e : ℕ}

def SameLosses (k b : ℕ) : Prop :=
  ∀ d a, a < 2^d → loss (cleared k) a d=loss (cleared b) a d

theorem at_most (k d : ℕ) : spent k d ≤ deficit k := by
  let n := max (horizon k) d
  have le : spent k d ≤ spent k n := lost_mono _ _ _ (le_max_right _ _)
  have hi : (places k).card+spent k n=k := old_deficit (le_max_left _ _)
  unfold deficit
  omega

theorem no_later (paid : spent k m=deficit k) (after : m ≤ d) (low : a < 2^d) :
    loss (cleared k) a d=0 := by
  have le : spent k m ≤ spent k d := lost_mono _ _ _ after
  have high := at_most k (d+1)
  rw [spent_step] at high
  have cost : loss (cleared k) a d ≤ level d (fun i => loss (cleared k) i d) :=
    single_le_sum (f:=fun i => loss (cleared k) i d) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr low)
  omega

theorem by_horizon (k : ℕ) : spent k (horizon k)=deficit k := by
  have h := total_loss k
  unfold spent deficit
  omega

/-- Equality of the counts on a copy that meets the original
    horizon forces every single local loss to agree. -/
theorem same_sites (enough : tri (horizon b) ≤ e) (close : k%2^e=b%2^e)
    (same : deficit k=deficit b) : SameLosses k b := by
  have view := common_view enough close
  have paid : spent k (horizon b)=deficit k :=
    view.2.2.trans ((by_horizon b).trans same.symm)
  intro d a small
  rcases lt_or_ge d (horizon b) with short|late
  · exact view.2.1 _ short a small
  · rw [no_later paid late small,no_later (by_horizon b) late small]

theorem same_total (same : SameLosses k b) : deficit k=deficit b := by
  let D := max (horizon k) (horizon b)
  have eq := tree_congr (P:=cleared k) (Q:=cleared b) (n:=D)
    (by decide : 0 < 2^0) (Nat.le_refl _) (fun x j small _ => same j x small)
  have a := old_deficit (b:=k) (le_max_left (horizon k) (horizon b))
  have c := old_deficit (b:=b) (le_max_right (horizon k) (horizon b))
  unfold D at eq
  unfold deficit
  omega

def samePositions (s : Finset ℕ) (N : ℕ) :=
  (range N).filter (fun r => ∀ b ∈ s, SameLosses (b+2^r) b)

theorem count_sites (s : Finset ℕ) (N : ℕ) :
    (copies s N).card ≤ (range (s.sup (fun i => tri (horizon i)))).card+(samePositions s N).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro r mem
  obtain ⟨lo,good⟩ := mem_filter.mp mem
  rw [mem_union,mem_range]
  by_cases early : r < s.sup (fun i => tri (horizon i))
  · exact Or.inl early
  refine Or.inr (mem_filter.mpr ⟨lo,?_⟩)
  intro i hi
  have below := Finset.le_sup (f:=fun i => tri (horizon i)) hi
  exact same_sites (below.trans (by omega : s.sup (fun i => tri (horizon i)) ≤ r))
    (Nat.add_mod_right _ _) (good i hi)

theorem sites_density (s : Finset ℕ) :
    Tendsto (fun N : ℕ => ((samePositions s N).card:ℝ)/N) atTop (𝓝 1) := by
  let M := s.sup fun i => tri (horizon i)
  have few : Tendsto (fun N : ℕ => (M:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have left : Tendsto (fun N : ℕ => ((copies s N).card:ℝ)/N-(M:ℝ)/N) atTop (𝓝 1) := by
    simpa using (density_one s).sub few
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le left (density_one s) ?_ ?_
  · intro N
    dsimp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have le := count_sites s N
    rw [card_range,add_comm] at le
    exact sub_le_iff_le_add.mpr (by exact_mod_cast le)
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro r mem
    obtain ⟨lo,ok⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨lo,fun i hi => same_total (ok _ hi)⟩

end Stripes.Mass

import NoDouble
import Unbounded

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Filter Topology
variable {S : Finset ℕ}

theorem local_limit (small : ∀ k ∈ S, k < 2^e) :
    Tendsto (fun X : ℕ => ((RunMass.before X e S).card:ℝ)/X) atTop
      (𝓝 ((S.card:ℝ)/2^e)) := by
  have high : Tendsto (fun X : ℕ => (S.card:ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have value : Tendsto (fun X : ℕ => ((RunMass.before X e S).card:ℝ)/X-S.card/2^e)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun X => abs_nonneg _)) ?_ high
    filter_upwards [eventually_gt_atTop 0] with X pos
    have big : 0 < (X:ℝ) := by exact_mod_cast pos
    rw [Function.comp_apply,← mul_div_cancel_left₀ ((S.card:ℝ)/2^e) big.ne',
      ← sub_div,abs_div,abs_of_pos big]
    exact div_le_div_of_nonneg_right (RunMass.error small X) big.le
  simpa using value.add (tendsto_const_nhds (x:=((S.card:ℝ)/2^e)))

def fraction : ℝ := (assured:ℝ)/2^83
def result : ℝ := fraction+total

theorem not_rational : Irrational result := by
  have h := Irrational.ratCast_add ((assured:ℚ)/2^83) irrational
  push_cast at h
  exact h

theorem Grid.limit (g : Grid S) :
    Tendsto (fun X : ℕ => ((combined S X).card:ℝ)/X) atTop (𝓝 result) := by
  have finite := local_limit (e:=83) g.small
  rw [g.amount] at finite
  apply (finite.add density).congr'
  refine Eventually.of_forall (fun X => ?_)
  change ((inGrid S X).card:ℝ)/X+((longCount X).card:ℝ)/X=((combined S X).card:ℝ)/X
  rw [combined,card_union_of_disjoint (separate_long g X),Nat.cast_add,add_div]

theorem extra (g : Grid S) :
    ∃ e z, z < 2^e ∧ ∀ X, Disjoint (combined S X) (RunMass.before X e {z}) ∧
      RunMass.before X e {z} ⊆ losingBelow X := by
  obtain ⟨e,z,_,lt,extra⟩ := unbounded_in_class 1 83 0 (by decide)
  refine ⟨e,z,lt,fun X => ⟨?_,?_⟩⟩
  · apply disjoint_left.mpr
    intro i mem h
    have rem := mem_singleton.mp (mem_filter.mp h).2
    exact separate_zero g (extra _ rem).1 mem
  intro i h
  obtain ⟨a,m⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,(extra _ (mem_singleton.mp m)).2⟩

theorem strict_gain {r t : ℝ} {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 r))
    (hg : Tendsto g atTop (𝓝 t)) (pos : 0 < t) :
    ∀ᶠ X in atTop, r+t/2 < f X + g X :=
  (hf.add hg).eventually (lt_mem_nhds (add_lt_add_right (half_lt_self pos) r))

set_option maxRecDepth 5000 in
/-- There are still positive-density omissions outside the explicit
    rule. This conclusion needs no limit for all losing inputs. -/
theorem lower_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      result+δ < ((losingBelow X).card:ℝ)/X := by
  obtain ⟨S,g⟩ := grid
  obtain ⟨e,z,small,more⟩ := extra g
  have tailLimit := local_limit (S:={z}) (e:=e)
    (fun _ h => by rwa [mem_singleton.mp h])
  rw [card_singleton,Nat.cast_one] at tailLimit
  have pos : 0 < (1:ℝ)/2^e := by positivity
  refine ⟨(1/(2:ℝ)^e)/2,by positivity,?_⟩
  have next := strict_gain g.limit tailLimit pos
  filter_upwards [next] with X passed
  change result+(1/(2:ℝ)^e)/2 <
    ((combined S X).card:ℝ)/X+((RunMass.before X e {z}).card:ℝ)/X at passed
  have inside := union_subset (guaranteed g X) (more X).2
  have bound := card_le_card inside
  rw [card_union_of_disjoint (more X).1] at bound
  rw [← add_div] at passed
  have count : ((combined S X).card:ℝ)+((RunMass.before X e {z}).card:ℝ) ≤
      ((losingBelow X).card:ℝ) := by exact_mod_cast bound
  exact passed.trans_le (div_le_div_of_nonneg_right count (by positivity : (0:ℝ) ≤ X))

end Stripes.Share

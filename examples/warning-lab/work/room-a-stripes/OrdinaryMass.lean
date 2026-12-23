import OrdinaryWords

noncomputable section
namespace Stripes.RunMass
open Finset Reflection Run Filter Topology
open Window.Settling (cleared)
open scoped Classical

variable {X k N : ℕ}

def direct (k : ℕ) : Prop :=
  ∃ a n p d, Shape a n p ∧ a < 2^d ∧ 0 < loss (cleared k) a d

def census (X : ℕ) := (range X).filter direct

def limitAt (X : ℕ) := 2*Density.bits X

theorem in_census (X : ℕ) :
    census X=(indices (limitAt X)).biUnion (block X) := by
  ext k
  rw [census,mem_filter,mem_range,mem_biUnion]
  constructor
  · rintro ⟨lt,a,n,p,d,g,lo,lost⟩
    obtain ⟨hit,two⟩ := Locator.necessary g lo lost
    have small := (Frequency.seed_small hit).1.trans_lt lt
    have le := g.depth_bound (small.trans (show X < 2^Density.bits X from Nat.lt_log2_self))
    have enough : n < limitAt X := by unfold limitAt Density.bits at *;omega
    have eq : address n p=a := by unfold address;have := g.form;omega
    obtain ⟨e,u,v,row⟩ := at_depth g.gap g.length
    have drop := row.law (address_shape g.gap g.length) k (i:=d) (by rwa [eq])
    rw [eq,two] at drop
    have present : k%2^depth n p ∈ losing a (depth n p) := by
      split at drop
      · rename_i h
        exact h.2
      · contradiction
    refine ⟨⟨n,p⟩,mem_sigma.mpr ⟨mem_range.mpr enough,mem_Ico.mpr ⟨g.gap,g.length⟩⟩,
      mem_filter.mpr ⟨mem_range.mpr lt,?_⟩⟩
    change k%2^depth n p ∈ losing (address n p) (depth n p)
    rwa [eq]
  · rintro ⟨⟨n,p⟩,mem,sub⟩
    have lower : 3 ≤ p := (inside mem).2.1
    have higher : p < n := (inside mem).2.2
    have g := address_shape lower higher
    obtain ⟨e,u,v,row⟩ := at_depth lower higher
    obtain ⟨lt,word⟩ := mem_filter.mp sub
    have paid := (row.at_split g k).2.mpr word
    exact ⟨mem_range.mp lt,_,_,_,_,g,row.lo,by omega⟩

theorem census_eq (X : ℕ) :
    (census X).card=∑ i ∈ indices (limitAt X), (block X i).card := by
  rw [in_census,card_biUnion (no_overlap X _)]

/-- Each progression can overpay or underpay by one partial period.
    Only addresses shorter than twice the bit length of X are needed. -/
theorem discrepancy (X : ℕ) :
    |((census X).card:ℝ)-X*subtotal (limitAt X)| ≤ 24*(Density.bits X:ℝ)^2 := by
  let h := limitAt X
  rw [census_eq,Nat.cast_sum,by_index,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (s:=indices h) (fun i hi => local_error hi X))
  rw [sum_const,nsmul_eq_mul]
  have bound : ((indices h).card:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast size_bound h
  apply (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 6)).trans
  unfold h limitAt
  push_cast
  exact le_of_eq (by ring)

theorem partial_limit : Tendsto subtotal atTop (𝓝 mass) := by
  have bound : BddAbove (Set.range subtotal) := by
    refine ⟨mass,?_⟩
    rintro _ ⟨n,rfl⟩
    exact below_mass n
  exact tendsto_atTop_ciSup monotone bound

theorem prefix_limit :
    Tendsto (fun X => subtotal (limitAt X)) atTop (𝓝 mass) := by
  have wide : Tendsto limitAt atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [(tendsto_atTop.mp Density.bits_top) n] with x hx
    unfold limitAt
    omega
  exact partial_limit.comp wide

theorem residual_limit :
    Tendsto (fun X => ((census X).card:ℝ)/X - subtotal (limitAt X)) atTop (𝓝 0) := by
  have high : Tendsto (fun X : ℕ => 24*((Density.bits X:ℝ)^2/X)) atTop (𝓝 0) := by
    simpa using (Density.power_over_input 2).const_mul 24
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun X => abs_nonneg _)) ?_ high
  filter_upwards [eventually_gt_atTop 0] with X pos
  have large : (0:ℝ) < X := by exact_mod_cast pos
  have eq : ((census X).card:ℝ)/X - subtotal (limitAt X) =
      ((census X).card-X*subtotal (limitAt X))/X := by
    rw [sub_div,mul_div_cancel_left₀ _ large.ne']
  rw [Function.comp_apply,eq,abs_div,abs_of_pos large,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (discrepancy X) large.le

/-- The asymptotic fraction of ordinary allowances with a direct
    loss in the family. No claim is made about all losing inputs. -/
theorem density :
    Tendsto (fun X : ℕ => ((census X).card:ℝ)/X) atTop (𝓝 mass) := by
  simpa using residual_limit.add prefix_limit

end Stripes.RunMass

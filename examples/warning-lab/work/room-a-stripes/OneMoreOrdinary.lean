import OneMoreFraction

noncomputable section
namespace Stripes.OneMore
open Finset Reflection Run RunMass Filter Topology
open Window.Settling (cleared)
open scoped Classical

variable {n p d a N X k : ℕ} {i : Index}

def witnessed (k : ℕ) := ∃ a n p d : ℕ, Shape a n p ∧ wins k a d

def census (X : ℕ) := (range X).filter witnessed

def site (X : ℕ) (i : Index) :=
  before X (exponent i+2) (inputs (address i.fst i.snd) (exponent i))

theorem incur (hit : witnessed k) : (Window.Roots.places k).card+2 ≤ k := by
  obtain ⟨a,n,p,d,_,seed,early|late⟩ := hit
  · rw [cleared_loss] at early
    exact places_of_gap (early ▸ loss_le (segment k k) seed.1)
  · have lo : a+2^d < 2^(d+1) := by rw [pow_succ];have := seed.1;omega
    unfold Stripes.Continue.costAt at late
    rw [cleared_loss] at late
    exact places_of_gap (late ▸ loss_le (segment k k) lo)

theorem covered_sites (X : ℕ) :
    census X=(indices (limitAt X)).biUnion (site X) := by
  ext k
  rw [census,mem_filter,mem_range,mem_biUnion]
  constructor
  · rintro ⟨lt,a,n,p,d,g,hit⟩
    have small := (Frequency.seed_small hit.1).1.trans_lt lt
    have le := g.depth_bound (small.trans (show X < 2^Density.bits X from Nat.lt_log2_self))
    have enough : n < limitAt X := by unfold limitAt Density.bits at *;omega
    have eq : address n p=a := by unfold address;have := g.form;omega
    obtain ⟨e,u,v,row⟩ := at_depth g.gap g.length
    rw [eq] at row
    have time := ((row.entry _ _).mp hit.1).1
    refine ⟨⟨n,p⟩,mem_sigma.mpr ⟨mem_range.mpr enough,mem_Ico.mpr ⟨g.gap,g.length⟩⟩,
      mem_filter.mpr ⟨mem_range.mpr lt,?_⟩⟩
    change k%2^(depth n p+2) ∈ inputs (address n p) (depth n p)
    rw [eq,← time]
    exact (accepts g k).mp hit
  · rintro ⟨i,mem,sub⟩
    obtain ⟨_,low,high⟩ := inside mem
    have g := address_shape low high
    obtain ⟨lt,word⟩ := mem_filter.mp sub
    exact ⟨mem_range.mp lt,_,_,_,exponent i,g,(accepts g k).mpr word⟩

theorem disjoint (X N : ℕ) : (indices N : Set Index).PairwiseDisjoint (site X) := by
  intro i hi j hj ne
  obtain ⟨_,ip,ni⟩ := inside hi
  obtain ⟨_,jp,nj⟩ := inside hj
  have left := address_shape ip ni
  have right := address_shape jp nj
  apply disjoint_left.mpr
  intro k l r
  have one : wins k (address i.fst i.snd) (exponent i) := (accepts left k).mpr (mem_filter.mp l).2
  have two : wins k (address j.fst j.snd) (exponent j) := (accepts right k).mpr (mem_filter.mp r).2
  obtain ⟨gap,len,_⟩ := Locator.unique left one.1 right two.1
  exact ne (Sigma.ext len (heq_of_eq gap))

theorem individual (mem : i ∈ indices N) (X : ℕ) :
    |((site X i).card:ℝ)-X*((tally i.fst i.snd:ℝ)/2^exponent i)| ≤ 28 := by
  obtain ⟨_,low,high⟩ := inside mem
  have eq := tally_eq low high
  have period := error (e:=exponent i+2) (S:=inputs (address i.fst i.snd) (exponent i))
    (fun _ h => small_word h) X
  change (inputs _ (exponent i)).card=_ at eq
  rw [eq,Nat.cast_mul,Nat.cast_ofNat,pow_add] at period
  have cancel : 4*(tally i.fst i.snd:ℝ)/(2^exponent i*2^2)=tally i.fst i.snd/2^exponent i := by
    field_simp;ring
  rw [cancel] at period
  have upper : (tally i.fst i.snd:ℝ) ≤ 7 := by exact_mod_cast (weight_bounds low high).2.2.1
  exact period.trans (by linarith)

theorem error_bound (X : ℕ) :
    |((census X).card:ℝ)-X*through (limitAt X)| ≤ 112*(Density.bits X:ℝ)^2 := by
  let h := limitAt X
  rw [covered_sites,card_biUnion (disjoint X _),Nat.cast_sum,sum_index,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (s:=indices h) (fun i hi => individual hi X))
  rw [sum_const,nsmul_eq_mul]
  have bound : ((indices h).card:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast size_bound h
  apply (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 28)).trans
  unfold h limitAt
  push_cast
  exact le_of_eq (by ring)

theorem frequency :
    Tendsto (fun X : ℕ => ((census X).card:ℝ)/X) atTop (𝓝 total) := by
  have wide : Tendsto limitAt atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [(tendsto_atTop.mp Density.bits_top) n] with x hx
    unfold limitAt
    omega
  have partialSum : Tendsto (fun X => through (limitAt X)) atTop (𝓝 total) :=
    (tendsto_atTop_ciSup increasing covered).comp wide
  have diff : Tendsto (fun X => ((census X).card:ℝ)/X-through (limitAt X)) atTop (𝓝 0) := by
    have high : Tendsto (fun X : ℕ => 112*((Density.bits X:ℝ)^2/X)) atTop (𝓝 0) := by
      simpa using (Density.power_over_input 2).const_mul 112
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun X => abs_nonneg _)) ?_ high
    filter_upwards [eventually_gt_atTop 0] with X pos
    have large : (0:ℝ) < X := by exact_mod_cast pos
    have eq : ((census X).card:ℝ)/X - through (limitAt X) =
        ((census X).card-X*through (limitAt X))/X := by
      rw [sub_div,mul_div_cancel_left₀ _ large.ne']
    rw [Function.comp_apply,eq,abs_div,abs_of_pos large,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (error_bound X) large.le
  simpa using diff.add partialSum

end Stripes.OneMore

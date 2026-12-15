import AllPeaks

/-! A single unknown remains after exact reduction. This also explains
why no least attained budget exists in the all-maximizers model. -/
noncomputable section
namespace RingLab.Probe.Band
open Filter Topology

def alpha := tightGap - 2/29
def beta := wideGap - 2/29
def limitCost (x : ℝ) := price x (alpha-x) (beta-x)

theorem curve_order : 0<alpha ∧ alpha<beta := by
  unfold alpha beta
  obtain ⟨a,b,c,_⟩ := certified_gaps
  unfold ceilingB at b
  constructor <;> linarith

theorem strict_charge {x y : ℝ} (h : 0<x) (l : x<y) : charge y<charge x :=
  div_lt_div_of_pos_left (by norm_num) (by positivity) (pow_lt_pow_left₀ l h.le (by decide))

theorem one_variable (E : ℝ) :
    Checkable E ↔ ∃ a, 0<a ∧ a<alpha ∧ limitCost a<E := by
  rw [reduction]
  constructor
  · rintro ⟨a,b,c,⟨ha,hb,hc,u,v⟩,fee⟩
    have h : b<alpha-a := by unfold alpha;linarith
    have k : c<beta-a := by unfold beta;linarith
    refine ⟨a,ha,by linarith,lt_of_lt_of_le ?_ fee⟩
    unfold limitCost price
    linarith [strict_charge hb h,strict_charge hc k]
  rintro ⟨a,ha,h,fit⟩
  let b := alpha-a
  let c := beta-a
  have lb : 0<b := sub_pos.mpr h
  have lc : 0<c := sub_pos.mpr (h.trans curve_order.2)
  have cont : ContinuousAt (fun t ↦ price a (b-t) (c-t)) 0 := by
    unfold price charge
    fun_prop (disch := simp [lb.ne',lc.ne'])
  have low : price a (b-0) (c-0)<E := by rw [sub_zero,sub_zero];exact fit
  have tail : ∀ᶠ t in 𝓝[>] (0:ℝ), price a (b-t) (c-t)<E :=
    (cont.eventually_lt continuousAt_const low).filter_mono nhdsWithin_le_nhds
  have lt : ∀ᶠ t in 𝓝[>] (0:ℝ), t<b ∧ t<c :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.Eventually.and (Iio_mem_nhds lb) (Iio_mem_nhds lc))
  obtain ⟨t,⟨cap,u,v⟩,pos⟩ := ((tail.and lt).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin)).exists
  refine ⟨_,_,_,⟨ha,sub_pos.mpr u,sub_pos.mpr v,?_,?_⟩,cap.le⟩
  · unfold b alpha;linarith
  unfold c beta;linarith

theorem always_less {E : ℝ} (ok : Checkable E) : ∃ F<E, Checkable F := by
  obtain ⟨a,lo,hi,cost⟩ := (one_variable E).mp ok
  obtain ⟨F,b,c⟩ := exists_between cost
  exact ⟨F,c,(one_variable F).mpr ⟨a,lo,hi,b⟩⟩

#print axioms one_variable
#print axioms always_less
end RingLab.Probe.Band

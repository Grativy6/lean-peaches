import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions
import CleanPeaches.Translation.Permits
import Mathlib.Tactic

/-! A stream can determine a target while every finite prefix at the very
same reference remains open. There is then no continuous test at that record. -/
namespace RingLab.History
open Set Filter Topology CleanPeaches
variable {W : Type*} {x : W} {stream : W → ℕ → ℝ} {P : W → Prop}

def prefixOf (s : W → ℕ → ℝ) (n : ℕ) (w : W) (i : Fin n) : ℝ := s w i

def Ambiguous (s : W → ℕ → ℝ) (p : W → Prop) (a : W) : Prop :=
  ∀ n, ∃ y, prefixOf s n y = prefixOf s n a ∧ ¬p y

theorem exact_and_open (hx : P x) (copies : Ambiguous stream P x)
    (separate : ∀ y z, stream y = stream z → (P y ↔ P z)) :
    CorpusReceipt.Decodes stream P (fun _ => ()) ∧
    Layer.Permits stream (fun _ => ()) P x ∧
    ∀ n, Layer.OpenAt (prefixOf stream n) (fun _ => ()) P x := by
  refine ⟨(CorpusReceipt.decodes_iff ..).mpr ?_,?_,?_⟩
  · exact fun y z e _ => propext (separate y z e)
  · exact fun y e _ => (separate y x e).mpr hx
  · intro n
    obtain ⟨y,h,miss⟩ := copies n
    exact ⟨fun yes => miss (yes y h rfl), fun no => no x rfl rfl hx⟩

theorem converging_copies (copies : Ambiguous stream P x) :
    ∃ y : ℕ → W, (∀ n, ¬P (y n)) ∧
      Tendsto (fun n => stream (y n)) atTop (𝓝 (stream x)) := by
  unfold Ambiguous at copies
  choose y eq bad using copies
  refine ⟨y,bad,tendsto_pi_nhds.mpr ?_⟩
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n h
  exact (congrFun (eq n) ⟨i,h⟩).symm

/-- Even a sound one-sided rule, accepting at this reference, cannot have
a neighborhood of acceptance within the reachable records. -/
theorem no_neighborhood (copies : Ambiguous stream P x)
    {accept : Set (ℕ → ℝ)} (sound : ∀ y, stream y ∈ accept → P y) :
    accept ∉ 𝓝[range stream] (stream x) := by
  obtain ⟨y,miss,lim⟩ := converging_copies copies
  have hr : Tendsto (fun n => stream (y n)) atTop (𝓝[range stream] (stream x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall (fun n => ⟨y n,rfl⟩)⟩
  intro neighborhood
  obtain ⟨n,hn⟩ := (hr.eventually neighborhood).exists
  exact miss n (sound (y n) hn)

#print axioms exact_and_open
#print axioms converging_copies
#print axioms no_neighborhood
end RingLab.History

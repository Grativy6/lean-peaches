import SharedAddresses
import LocalBudget
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s t : Finset ℕ} {F : R[X]} {f : ℕ → ℕ} {i j k w b : ℕ}

theorem Same.missing (h : Same s t f) (hi : i∈s) :
    Set.BijOn f (s.erase i) (t.erase (f i)) := by
  refine ⟨?_,h.one.mono (Finset.erase_subset _ _),?_⟩
  · intro a ha
    obtain ⟨ne,p⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun e => ne (h.one p hi e),h.maps p⟩
  · intro a ha
    obtain ⟨ne,p⟩ := mem_erase.mp ha
    obtain ⟨x,hx,rfl⟩ := h.onto p
    have diff : x≠i := fun e => ne (congrArg f e)
    exact ⟨x,mem_erase.mpr ⟨diff,hx⟩,rfl⟩

theorem Same.rent_eq (h : Same s t f) (hi : i∈s) :
    rent s i=rent t (f i) := by
  obtain ⟨m,o,p⟩ := h.missing hi
  apply Finset.sum_bij (fun a _ => f a) (fun _ h => m h) (fun _ a _ b => o a b)
  · intro b hb;obtain ⟨a,ha,v⟩ := p hb; exact ⟨a,ha,v⟩
  · intro a ha
    exact (h.bits _ hi _ (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).symm

theorem Same.radius_eq (h : Same s t f) (hi : i∈s) :
    radius s i=radius t (f i) := by
  obtain ⟨m,_,p⟩ := h.missing hi
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    have e := reach le_rfl (show f a∈t.erase (f i) from m ha)
    rwa [h.bits _ hi _ (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm] at e
  · apply Finset.sup_le
    intro a ha
    obtain ⟨j,hj,rfl⟩ := p ha
    rw [h.bits _ hi _ (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm]
    exact reach le_rfl hj

theorem Same.total (h : Same s t f) (g : ℕ → ℕ → ℕ) :
    (∑ i ∈ s, g (rent s i) (radius s i))=∑ j ∈ t, g (rent t j) (radius t j) := by
  apply Finset.sum_bij (fun a _ => f a) (fun _ e => h.maps e) (fun _ a _ c => h.one a c)
  · intro j hj;obtain ⟨a,ha,v⟩ := h.onto hj; exact ⟨a,ha,v⟩
  · intro j hj
    rw [h.rent_eq hj,h.radius_eq hj]

theorem Same.top (h : Same s t f) : threshold s=threshold t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi;rw [h.rent_eq hi,h.radius_eq hi]
    exact to_top (h.maps hi)
  · apply Finset.sup_le
    intro j hj
    obtain ⟨i,hi,rfl⟩ := h.onto hj
    rw [←h.rent_eq hi,←h.radius_eq hi]
    exact to_top hi

theorem other_plan (H : Meter 137 127 134 t) :
    billBits t 134=351 ∧ rowBits t=997 ∧ stopAt t 134=13 ∧ volume t 127=2816 := by
  obtain ⟨f,same⟩ := record_shape H.normal short_complete.normal short_complete.present
  exact ⟨(same.total (fun a b => a+b-134)).trans short_numbers.2.2.2.1,
    (same.total (fun _ b => b)).trans short_numbers.2.2.2.2,
    (congrArg (fun a => a-134) same.top).trans short_start,
    (same.total (fun a _ => 2^(a-127))).trans short_numbers.2.2.1⟩

theorem any_list_351 (B m : ℕ) (later : 13≤B) :
    (∃ u : Finset ℕ, Meter 137 127 134 u ∧
      ∃ f, (∑ i∈u, f i)≤m ∧ Supported 137 u f B) ↔ 351≤m := by
  constructor
  · rintro ⟨u,H,h⟩
    have price := (other_plan H).1
    have high := (other_plan H).2.2.1.trans_le later
    exact price.symm.trans_le ((sum_price H high).mp h)
  exact fun low => ⟨short137,short_complete,(exact_351 _ _ later).mpr low⟩

end Window.Addresses

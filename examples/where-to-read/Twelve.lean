import AllMenus

/-! Six choices for the last address. Only one of the two choices
for the second address minimizes the number of tags afterward. -/
namespace PrimeWorkshop.Column
open Handle

def route (a z s : ℕ) :=
  if 19 ≤ s then z else if a = 2 then chooseColumn 3 s else greedy s

def save (a i : ℕ) :=
  if 19 ≤ i then 29 else if a = 2 then label 3 i else mark i

def finish (a z t : ℕ) :=
  if t = 29 then interpret 19 z else if a = 2 then decode t else readMark t

def charge (a : ℕ) := if a = 2 then 4 else 5

variable {a z s : ℕ}

theorem early2 : ∀ s ∈ positions 18, chooseColumn 3 s < 19 ∧
    label 3 (chooseColumn 3 s) < 29 ∧ chooseColumn 3 s ∈ ({1,2,6,12,18} : Finset ℕ) := by
  decide +kernel

theorem early3 : ∀ s ∈ positions 18, greedy s < 19 ∧
    mark (greedy s) < 29 ∧ greedy s ∈ ({1,3,6,12,18} : Finset ℕ) := by
  decide +kernel

theorem serve_family (h : shape a z) :
    validPlan 23 (route a z) (pattern a z) (fun i => finish a z (save a i)) := by
  intro x cap pre
  by_cases late : 19 ≤ ask x
  · have addr : route a z (ask x) = z := by simp [route,late]
    have lim : limit 19 = 28 := (small_limit le_rfl).trans (by decide +kernel)
    have ok := serve (s:=19) late (cap.trans h.2.1) (h.2.2.trans_eq lim.symm) pre
    have size : 19 ≤ z := by have := h.2.1;omega
    rw [addr]
    refine ⟨by simp [pattern],?_⟩
    simpa [finish,save,size,good] using ok
  have small := ask_mem (show ask x ≤ 18 by omega)
  rcases h.1 with rfl|rfl
  · obtain ⟨short,tag,mem⟩ := early2 _ small
    have ok := realizes cap pre ((tables 3 (by decide)).2.2 _ (ask_mem cap))
    have sub : ({1,2,6,12,18} : Finset ℕ) ⊆ pattern 2 z := by simp [pattern]
    simp only [route,late,ite_false,ite_true]
    refine ⟨sub mem,?_⟩
    simpa [good,works,save,finish,not_le_of_gt short,tag.ne] using ok
  obtain ⟨short,tag,mem⟩ := early3 _ small
  have ok := (greedy_ok x cap pre).2
  have sub : ({1,3,6,12,18} : Finset ℕ) ⊆ pattern 3 z := by simp [pattern]
  rw [show route 3 z (ask x) = greedy (ask x) by simp [route,late]]
  refine ⟨sub mem,?_⟩
  simpa [good,save,finish,not_le_of_gt short,tag.ne] using ok

def witnessList (a : ℕ) := if a = 2 then signals.tail else signals

theorem prices (h : shape a z) :
    (pattern a z).card = 6 ∧
    ((pattern a z).image (save a)).card = charge a ∧
    holes (pattern a z) (witnessList a) ∧
    ((witnessList a).map Prod.snd).toFinset.card = charge a := by
  obtain ⟨ea,lo,hi⟩ := h
  unfold holes
  rcases ea with rfl|rfl <;> interval_cases z <;> decide +kernel

theorem costs (h : shape a z) (c : ℕ) :
    canTag (pattern a z) c ↔ charge a ≤ c := by
  obtain ⟨_,paid,loss,count⟩ := prices h
  constructor
  · intro ok
    exact count.ge.trans (missed loss ok)
  intro le
  refine ⟨save a,finish a z,paid.le.trans le,?_⟩
  exact fun x cap pre => ⟨_,serve_family h x cap pre⟩

def options := (({2,3} : Finset ℕ) ×ˢ Finset.Icc 23 28).image fun t => pattern t.1 t.2

theorem twelve : options.card = 12 := by decide +kernel

theorem optimal_menu (L : Finset ℕ) :
    L.card = 6 ∧ possibleMenu L ↔ L ∈ options := by
  constructor
  · rintro ⟨size,ok⟩
    obtain ⟨a,z,⟨sel,lo,hi⟩,rfl⟩ := form size.le ok
    exact Finset.mem_image.mpr ⟨(a,z),Finset.mem_product.mpr
      ⟨by simpa using sel,Finset.mem_Icc.mpr ⟨lo,hi⟩⟩,rfl⟩
  intro mem
  obtain ⟨⟨a,z⟩,h,rfl⟩ := Finset.mem_image.mp mem
  have cfg : shape a z := by simpa [shape,Finset.mem_Icc] using h
  exact ⟨(prices cfg).1,_,_,serve_family cfg⟩

#print axioms costs
#print axioms optimal_menu
#print axioms twelve
end PrimeWorkshop.Column

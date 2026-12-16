import Profiles

/-! With the same number of addresses at the measuring desk,
the greedy choice can require an extra bit on the return trip. -/
namespace PrimeWorkshop.Column
open Handle

def greedy (s : ℕ) :=
  if s = 1 then 1 else if s ≤ 3 then 3 else if s ≤ 6 then 6 else
  if s ≤ 12 then 12 else if s ≤ 18 then 18 else 28

def greedySet := (positions 23).image greedy

def retained (c : ℕ) :=
  ∃ (t : ℕ → ℕ) (f : ℕ → ℕ → ℕ), (greedySet.image t).card ≤ c ∧
    validPlan 23 greedy greedySet (fun i => f (t i))

def mark (i : ℕ) := if i ≤ 3 then 0 else i
def beginAt (i : ℕ) := if i = 6 then 4 else if i = 12 then 7 else if i = 18 then 13 else 19
def readMark (t : ℕ) := if t = 0 then exceptOne 3 else interpret (beginAt t) t

theorem first_group {x : Case} (h : ask x ≤ 3) (pre : clear x) :
    works (exceptOne 3) x (greedy (ask x)) := by
  have pos := (query_first x).1.1
  have high : ask x < x.p := x.ok.2.2
  by_cases one : ask x = 1
  · apply ordinary pre
    rw [band,one]
    simp [greedy,x.ok.1.one_lt]
  rw [greedy,ite_eq_right one,ite_eq_left h]
  by_cases highP : 3 < x.p
  · exact ordinary pre (band.mpr ⟨h,highP⟩)
  have y : x.p = 3 := by omega
  have row : x.n = 4 := by unfold ask gap at *;omega
  have seen : reading x.n x.g 3 = 1 := by
    unfold clear prior reading gap at pre
    rw [row,y] at pre
    rw [reading,row,show Nat.choose 4 3 = Nat.choose 4 (4-3) by decide]
    exact pre
  exact ⟨by decide,by omega,by simp [exceptOne,seen,y]⟩

def checkBlock (s : ℕ) :=
  let i := greedy s
  let a := beginAt i
  a ≤ 19 ∧ a ≤ s ∧ s ≤ i ∧ i ≤ finiteLimit a ∧ 3 < i

theorem greedy_ok : validPlan 23 greedy greedySet (fun i => readMark (mark i)) := by
  intro x cap pre
  have pos := (query_first x).1.1
  refine ⟨Finset.mem_image_of_mem _ (ask_mem cap),?_⟩
  by_cases low : ask x ≤ 3
  · have lo : greedy (ask x) ≤ 3 := by rw [greedy];split_ifs <;> omega
    simpa [good,works,readMark,mark,lo] using first_group low pre
  have checked : ∀ s ∈ Finset.Icc 4 23, checkBlock s := by
    unfold checkBlock
    decide +kernel
  obtain ⟨small,start,early,lim,gt⟩ := checked (ask x) (Finset.mem_Icc.mpr ⟨by omega,cap⟩)
  rw [←small_limit small] at lim
  simpa [good,mark,readMark,not_le_of_gt gt,show greedy (ask x) ≠ 0 by omega] using
    serve start early lim pre

def signals : List (ℕ × ℕ) := [(2,3),(4,5),(7,11),(13,17),(19,23)]

theorem forced {t : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (ok : validPlan 23 greedy greedySet (fun i => f (t i))) :
    ({3,5,11,17,23} : Finset ℕ) ⊆ (greedySet.image t).image (fun j => f j 1) := by
  have check : ∀ y ∈ signals, 0 < y.1 ∧ y.1 ≤ 23 ∧ y.1 < y.2 ∧ y.2.Prime ∧
      y.2 ≤ greedy y.1 := by decide +kernel
  rw [show ({3,5,11,17,23} : Finset ℕ) = (signals.map Prod.snd).toFinset by decide]
  intro p hp
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨positive,cap,lt,pr,big⟩ := check _ mem
  have worksAt : handles y.1 (greedy y.1) (fun i => f (t i)) := by
    intro x e pre
    rw [←e]
    exact (ok x (e.le.trans cap) pre).2
  have address : greedy y.1 ∈ greedySet :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨positive,cap⟩)
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem t address,
    pure_miss (dec:=fun i => f (t i)) (i:=greedy y.1) positive lt pr worksAt (.inr big)⟩

theorem greedy_cost (c : ℕ) : retained c ↔ 5 ≤ c := by
  constructor
  · rintro ⟨t,f,cap,ok⟩
    have le := (Finset.card_le_card (forced ok)).trans (Finset.card_image_le.trans cap)
    exact (show 5 = ({3,5,11,17,23} : Finset ℕ).card by decide).le.trans le
  exact fun le => ⟨mark,readMark,(by decide +kernel : (greedySet.image mark).card ≤ 5).trans le,
    greedy_ok⟩

theorem same_addresses :
    greedySet.card = 6 ∧ (sent 3).card = 6 ∧ ¬retained 4 ∧ tagged 23 6 4 := by
  rw [greedy_cost,exact_trade]
  decide +kernel

#print axioms greedy_cost
#print axioms same_addresses
end PrimeWorkshop.Column

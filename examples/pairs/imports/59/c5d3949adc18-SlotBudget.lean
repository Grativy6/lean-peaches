import TeachFour

namespace Changes
open PrimeWorkshop.Frontier
open PrimeWorkshop

def passes (n k : ℕ) (D : List ℕ) := ∀ I, valid n k I → value n I ≠ 1 →
    ∃ p ∈ D, p.Prime ∧ p ∣ value n I
def minimum (n k : ℕ) (D : List ℕ) := D.Nodup ∧ passes n k D ∧
    ∀ E : List ℕ, E.Nodup → passes n k E → D.length ≤ E.length
def keeps (D : ℕ → List ℕ) := ∀ i j, i≤j → ∀ p ∈ D i, p ∈ D j
def grows (n : ℕ) := ∃ D, keeps D ∧ ∀ k, minimum n k (D k)
def costs (b : ℕ → ℕ) :=
  ∃ D, keeps D ∧ ∀ k, ((D k).Nodup ∧ passes 820 k (D k)) ∧ (D k).length ≤ b k

theorem convertRoster {n k : ℕ} {D : List ℕ} :
    passes n k D ↔ serves n k D.toFinset := by simp only [passes,serves,List.mem_toFinset]

theorem from_set {n k : ℕ} {D : Roster} (h : best n k D) :
    minimum n k D.toList := by
  refine ⟨D.nodup_toList,convertRoster.mpr (by rw [Finset.toList_toFinset];exact h.1),?_⟩
  intro E nd g
  rw [Finset.length_toList,←List.toFinset_card_of_nodup nd]
  exact h.2 _ (convertRoster.mp g)

theorem as_finset {n k : ℕ} {D : List ℕ} (h : minimum n k D) :
    best n k D.toFinset := by
  refine ⟨convertRoster.mp h.2.1,?_⟩
  intro E ok
  rw [List.toFinset_card_of_nodup h.1,←Finset.length_toList E]
  exact h.2.2 _ E.nodup_toList (convertRoster.mpr (by rwa [Finset.toList_toFinset]))

theorem formal (n : ℕ) : grows n ↔ chain n := by
  constructor
  · rintro ⟨D,inc,opt⟩
    refine ⟨fun k => (D k).toFinset,?_,fun k => as_finset (opt k)⟩
    exact fun i j h p hp => List.mem_toFinset.mpr (inc i j h p (List.mem_toFinset.mp hp))
  · rintro ⟨D,inc,opt⟩
    refine ⟨fun k => (D k).toList,?_,fun k => from_set (opt k)⟩
    exact fun _ _ h _ hp => Finset.mem_toList.mpr (inc h (Finset.mem_toList.mp hp))

theorem price (k : ℕ) : ∃ D, minimum 820 k D ∧ D.length=Growth.price k := by
  refine ⟨(Growth.best k).toList,from_set ?_,by rw [Finset.length_toList,Growth.length]⟩
  refine ⟨(same_question ..).mpr (Growth.ok _),?_⟩
  intro E h
  rw [Growth.length]
  exact Growth.minimum ((same_question ..).mp h)

theorem pay (b : ℕ → ℕ) (lo : ∀ k, Growth.price k≤b k) (later : Bool)
    (high : Growth.price (if later then 4 else 3)+1 ≤ b (if later then 4 else 3)) :
    costs b := by
  have h := Growth.valid_run later
  refine ⟨fun k => (Growth.grow later k).toList,?_,?_⟩
  · exact fun _ _ le _ hp => Finset.mem_toList.mpr (h.1 le (Finset.mem_toList.mp hp))
  · intro k
    refine ⟨⟨Finset.nodup_toList _,convertRoster.mpr ?_⟩,?_⟩
    · rw [Finset.toList_toFinset,same_question]
      exact h.2 _
    · rw [Finset.length_toList,Growth.bill]
      by_cases E : k = (if later then 4 else 3)
      · rw [ite_eq_left E,E]
        exact high
      · rw [ite_eq_right E]
        exact lo k

theorem schedule (b : ℕ → ℕ) : costs b ↔
    (∀ k, Growth.price k≤b k) ∧ (7≤b 3 ∨ 10≤b 4) := by
  constructor
  · rintro ⟨D,inc,ok⟩
    have run : Growth.run (fun k => (D k).toFinset) :=
      ⟨fun i j le p h => List.mem_toFinset.mpr (inc i j le _ (List.mem_toFinset.mp h)),
        fun k => (same_question ..).mp (convertRoster.mp (ok k).1.2)⟩
    have l (k : ℕ) : (D k).toFinset.card ≤ b k := (D k).toFinset_card_le.trans (ok k).2
    refine ⟨fun k => (Growth.minimum (run.2 k)).trans (l k),?_⟩
    exact (Growth.unavoidable run).imp (fun h => h.trans (l 3)) (fun h => h.trans (l 4))
  · rintro ⟨lo,h|h⟩
    · exact pay b lo false h
    · exact pay b lo true h

end Changes

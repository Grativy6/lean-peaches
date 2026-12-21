import Controller

noncomputable section
namespace Slots
open Online Staircase OnePlateau

/-- Earliest place to see a difference between two placements of
    the flat segment. The public all-hit outcome is still identical. -/
theorem gap_one {n k p q : ℕ} (p_lt : p < q) (q_lt : q < k) (less : k<n) :
    profile n k q ramp (p+2) = profile n k p ramp (p+2) + 1 := by
  have inRange : p+2≤n := by omega
  rw [exact_profile q_lt less.le _ inRange,
      exact_profile (p_lt.trans q_lt) less.le _ inRange]
  have zero : loss n k q (p+2) = 0 := by unfold loss;omega
  have one : loss n k p (p+2) = 1 := by unfold loss;omega
  rw [zero,one]
  norm_num [tri]

theorem one_place {n k : ℕ} {F : Profile} (less : k<n)
    (real : realizable n k ramp F) (h : F n = tri n-tri (n-k)) :
    ∃! p : ℕ, p<k ∧ ∀ i, i≤n → F i = profile n k p ramp i := by
  obtain ⟨p,pk,all⟩ := (all_winners less.le real).mp h
  refine ⟨p,⟨pk,all⟩,?_⟩
  rintro q ⟨qk,e⟩
  rcases lt_trichotomy p q with l|eq|r
  · have d := gap_one l qk less
    linarith only [d,e (p+2) (by omega),all (p+2) (by omega)]
  · exact eq.symm
  · have d := gap_one r pk less
    linarith only [d,e (q+2) (by omega),all (q+2) (by omega)]

/-- One anonymous hit flag generalizes to every positive horizon. -/
def anyCredit (c : ℝ) (j : ℕ) := if j = 0 then 0 else c

theorem first_only {n : ℕ} (hn : 0<n) {w : Profile} (hw : ∀ i, i<n → 0 ≤ w i) {c : ℝ} :
    possible n w (anyCredit c) ↔ 0 ≤ c ∧ ∀ i, i<n → c ≤ w i := by
  rw [Online.criterion]
  constructor
  · rintro ⟨_,h⟩
    have first (i : ℕ) (l : i<n) := h i l 0 (Nat.zero_le i)
    simp [delta,anyCredit] at first
    exact ⟨(first 0 hn).1,fun i l => (first i l).2⟩
  · rintro ⟨p,a⟩
    refine ⟨rfl,fun i l j _ => ?_⟩
    cases j
    · simpa [delta,anyCredit] using And.intro p (a i l)
    · simp [delta,anyCredit,hw i l]

theorem flag (n : ℕ) (c : ℝ) :
    PrivateState.consistent n (anyCredit c) (fun h => decide (0 < hits h)) := by
  intro h g _ _ eq b
  have e : (0<hits h ↔ 0<hits g) := by simpa using eq
  cases b
  · simp [PrivateState.pay,pass_hits,e]
  · have z : hits h = 0 ↔ hits g = 0 := by omega
    simp [PrivateState.pay,delta,anyCredit,true_hits,z]

theorem minimum_flag {n : ℕ} (hn : 2≤n) {c : ℝ} (ne : c ≠ 0)
    {S : Type} {r : History → S}
    (m : PrivateState.consistent n (anyCredit c) r) : r [false] ≠ r [true] := by
  intro eq
  have p := (m [false] [true] rfl (by simp;omega) eq true).1
  simp [PrivateState.pay,delta,anyCredit,hits] at p
  exact ne p

/-- If count itself is hidden among nonempty histories, even one
    interior observation removes all positive anonymous credit. -/
theorem caught {n r : ℕ} (rn : r<n) (rp : 0<r) {w : Profile} {p : Policy}
    (v : Valid n w p) {c : ℝ} (g : reports n (anyCredit c) p) (a : Watch.safeAt n r p) :
    c = 0 := by
  have s := (Watch.checkpoint v g rn).mp a 0 rp
  simpa [delta,anyCredit] using s

end Slots

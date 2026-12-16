import Bridge

/-! A successful row certificate yields nested unrestricted minima at every
budget. Once the full roster is optimal it remains so forever. -/
namespace PrimeWorkshop.Frontier.Mask

variable {ps bs : List ℕ} {n k data : ℕ}

def lengthAt (ps bs : List ℕ) (k : ℕ) := bs[k]?.getD ps.length

theorem relax {j : ℕ} {D : Roster} (le : k ≤ j) (ok : serves n j D) : serves n k D :=
  fun I hi => ok I ⟨hi.1.trans le,hi.2⟩

theorem prices (pool : Pool n ps) (rec0 : records n k (ps.map (marked n)) data)
    (passed : checkSteps n (ps.map (marked n)) data bs = true) (j : ℕ) :
    best n (k+j) (takeSet ps (lengthAt ps bs j)) ∧
      (takeSet ps (lengthAt ps bs j)).card = lengthAt ps bs j := by
  induction bs generalizing k data j with
  | nil =>
    rw [checkSteps,List.length_map] at passed
    obtain ⟨bestK,e,_⟩ := optimal pool rec0 passed
    have covers := complete pool (k+j)
    rw [←all_slots] at covers
    have le : k ≤ k+j := by omega
    simpa [lengthAt] using And.intro (show best n (k+j) (takeSet ps ps.length) from
      ⟨covers,fun _ h => bestK.2 _ (relax le h)⟩) e
  | cons b bs ih =>
    rw [checkSteps,Bool.and_eq_true,List.length_map] at passed
    cases j with
    | zero =>
      obtain ⟨good,e,_⟩ := optimal pool rec0 passed.1
      exact ⟨good,e⟩
    | succ j =>
      rw [show k+j.succ = k+1+j by omega]
      exact ih (advance rec0) passed.2 j

theorem checked (small : n ≤ 820) (passed : check n ps bs = true) : chain n := by
  rw [check,Bool.and_eq_true] at passed
  have all := prices (pool_ok small passed.1) (initial n _) passed.2
  simp only [zero_add] at all
  refine ⟨fun k => takeSet ps (lengthAt ps bs k),?_,fun k => (all k).1⟩
  intro i j le
  have mono := (all i).1.2 _ (relax le (all j).1.1)
  rw [(all i).2,(all j).2] at mono
  exact Finset.image_subset_image (Finset.range_mono mono)

theorem group {hints : List Hint} (pass : rows n hints = true)
    (lo : n ≤ k) (hi : k < n + hints.length) (small : k ≤ 820) : chain k := by
  induction hints generalizing n with
  | nil => simp at hi;omega
  | cons h tail ih =>
    obtain ⟨ps,bs⟩ := h
    rw [rows,Bool.and_eq_true] at pass
    by_cases eq : n = k
    · subst n
      exact checked small pass.1
    rw [List.length_cons] at hi
    exact ih pass.2 (by omega) (by omega)

end PrimeWorkshop.Frontier.Mask

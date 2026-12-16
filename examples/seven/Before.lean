import AllModuli
import Fixed

/-! An intact record is made *before* the list is damaged. The original
view cannot in general be substituted by a function of the surviving list. -/
namespace Seven
open Finset BinarySlices.Ticket CleanPeaches.CorpusReceipt

def survives {α : Type} (m e : ℕ) (prior : Model → α) :=
  ∀ i j r, prior i = prior j → stretch e (row m i) r → stretch e (row m j) r → i = j

theorem saved {k : ℕ} (hk : 1 ≤ k) (e : ℕ) : survives (2^k) e (trit (2^k)) :=
  fun _ _ _ h _ _ => one_trit hk h

theorem from_remnant {α : Type} {m e : ℕ} (hm : 2 ≤ m) (enough : 2*m ≤ e)
    (f : Finset ℕ → α) :
    ∃ r s, stretch e (row m 1) r ∧ stretch e (row m 2) s ∧ r = s ∧ f r = f s := by
  obtain ⟨r,b,c⟩ := (priceCrossover m hm e).mpr enough
  exact ⟨r,r,b,c,rfl,rfl⟩

open scoped Classical in
theorem with_primes {k : ℕ} (hk : 2 ≤ k) (e : ℕ) :
    survives (2^k) e (view k) ↔ e < if closed k then 2*2^k else 4*2^k-2 := by
  classical
  have hm := lower (by omega : 1 ≤ k)
  split_ifs with all
  · constructor
    · intro ok
      by_contra! le
      obtain ⟨r,b,c⟩ := (priceCrossover _ hm _).mpr le
      exact (by decide : (1:Model) ≠ 2) (ok 1 2 r
        ((collapsed hk all 1).trans (collapsed hk all 2).symm) b c)
    exact fun h _ _ _ _ a b => (three hm h a).symm.trans (three hm h b)
  have cost (j : Model) (hj : j ≠ 0) :
      (∃ r, stretch e (row (2^k) 0) r ∧ stretch e (row (2^k) j) r) ↔ 4*2^k-2 ≤ e := by
    have lt : left (2^k) 0 < left (2^k) j := by
      simp [left,hj]
      split <;> omega
    rw [collision hm lt,priceA]
  constructor
  · intro ok
    by_contra! le
    have no (j : Model) (hj : j ≠ 0) (eq : view k 0 = view k j) : False := by
      obtain ⟨r,a,b⟩ := (cost j hj).mpr le
      exact hj (ok _ _ _ eq a b).symm
    rcases ambiguous hk with h|h
    · exact no 1 (by decide) h
    exact no 2 (by decide) h
  intro small i j r same a b
  apply (decodes_iff ..).mp (one_bit hk all) i j same
  by_cases x : i = 0
  · subst i
    by_cases y : j = 0
    · rw [y]
    exact (small.not_ge ((cost j y).mp ⟨r,a,b⟩)).elim
  by_cases y : j = 0
  · subst j
    exact (small.not_ge ((cost i x).mp ⟨r,b,a⟩)).elim
  simp [exceptional,x,y]

theorem short (e : ℕ) : survives 2 e (view 1) := by
  obtain ⟨r,ok⟩ := zero_bit
  intro i j _ eq _ _
  apply (decodes_iff ..).mp ok i j eq
  exact (by decide : ∀ a b : Fin (2^0), a = b) _ _
end Seven

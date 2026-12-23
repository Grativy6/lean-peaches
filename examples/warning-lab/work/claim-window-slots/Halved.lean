import Single
import DeepTwenty
namespace Window.Slots
open Window.K Window.Warning Window.Samples Window.Rung Window.Cover Finset

-- No chart or irreducibility test is an input to this bound.
theorem later_tail {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (all : ∀ n∈s, budget k≤n.log2 ∧ Extra n k) : s.card≤k := by
  have two : 2≤k := by omega
  have label (n : ℕ) : ∃ a : End, n∈s → a∈atlas k (ask k) 0 ∧ Window.Cover.Fits a n := by
    by_cases mem : n∈s
    · obtain ⟨lo,h⟩ := all n mem
      obtain ⟨a,mem,fit⟩ := mark two h ((budget_base hk).trans lo)
      exact ⟨a,fun _ => ⟨mem,fit⟩⟩
    · exact ⟨(0,0),fun h => (mem h).elim⟩
  choose f ok using label
  apply le_trans _ (atlas_bound k (ask k) 0 (by omega))
  apply card_le_card_of_injOn f (fun n hn => (ok n hn).1)
  intro x hx y hy e
  have matchY := (ok y hy).2
  rw [←e] at matchY
  have agree := suffix two (ok x hx).1 (ok x hx).2 matchY
  obtain ⟨a,p⟩ := all x hx
  obtain ⟨b,q⟩ := all y hy
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (unique_suffix hk p q a lt agree).elim
  · exact eq
  · exact (unique_suffix hk q p b gt agree.symm).elim

theorem one_and_later {k : ℕ} (hk : 16≤k)
    (first : ∀ n, Extra n k → n<2^budget k → n=2*k+1)
    (s : Finset ℕ) (all : ∀ n∈s, Extra n k) : s.card≤k+1 := by
  have bound : (s.erase (2*k+1)).card≤k := by
    apply later_tail hk
    intro n mem
    obtain ⟨ne,hn⟩ := mem_erase.mp mem
    have h := all _ hn
    have lt := (power_iff _ _).mp h
    exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt (fun p => ne (first n h p))),h⟩
  by_cases h : 2*k+1 ∈ s
  · rw [card_erase_of_mem h] at bound
    omega
  · rw [erase_eq_of_notMem h] at bound
    omega

theorem thresholds :
    budget 16=163872 ∧ budget 18=206816 ∧ budget 20=254752 := by decide +kernel

set_option exponentiation.threshold 1200000

theorem seventeen (s : Finset ℕ) (hits : ∀ n∈s, Extra n 16) : s.card≤17 := by
  refine one_and_later (by decide : 16≤16) ?_ s hits
  intro n h small
  exact (million_bits n (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : budget 16≤1048572)))).mp h

theorem nineteen (s : Finset ℕ) (hits : ∀ n∈s, Extra n 18) : s.card≤19 := by
  refine one_and_later (by decide : 16≤18) ?_ s hits
  intro n h small
  exact (eighteen_million n (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : budget 18≤1048578)))).mp h

theorem twenty_one (s : Finset ℕ) (hits : ∀ n∈s, Extra n 20) : s.card≤21 := by
  refine one_and_later (by decide : 16≤20) ?_ s hits
  intro n h small
  exact (twenty_prefix n (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : budget 20≤262146)))).mp h

end Window.Slots

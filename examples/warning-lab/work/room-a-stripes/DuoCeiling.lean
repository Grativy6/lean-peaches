import DuoDensity
import Unbounded

noncomputable section
namespace Stripes.Duo
open Finset Slide Window.Roots
open scoped Classical

/-- The finite test can pass with a loss as large as prescribed at
    ANY position in the proposed run. The true block at 6063 has this
    same low word. The modulus of the deeper class is existential. -/
theorem hidden (j h : ℕ) (inside : j < 44) :
    ∃ p r : ℕ, 83 ≤ p ∧ r < 2^p ∧ r%2^83=6063 ∧
      ∀ s : ℕ, s%2^p=r → s%2^83 ∈ retained ∧
        (places (s+j)).card+2*h ≤ s+j := by
  obtain ⟨p,b,le,short,hit⟩ := unbounded_in_class h 83 (6063+j) (by omega)
  have low := (hit b (Nat.mod_eq_of_lt short)).1
  have pos := Nat.mod_le b (2^83)
  have carry : b-j ≡ 6063 [MOD 2^83] := by
    have raw : b ≡ 6063+j [MOD 2^83] := by
      rw [Nat.ModEq,low,Nat.mod_eq_of_lt (by omega : 6063+j<2^83)]
    exact (Nat.ModEq.add_right_cancel' j) (by rwa [Nat.sub_add_cancel (by omega)])
  refine ⟨p,b-j,le,by omega,by exact (show (b-j)%2^83=6063%2^83 from carry).trans (by decide),?_⟩
  intro s same
  have eq : s ≡ b-j [MOD 2^p] := by rw [Nat.ModEq,same,Nat.mod_eq_of_lt (by omega)]
  have read := eq.add_right j
  rw [Nat.sub_add_cancel (by omega),Nat.ModEq,Nat.mod_eq_of_lt short] at read
  have more : s ≡ 6063 [MOD 2^83] := (eq.of_dvd (pow_dvd_pow _ le)).trans carry
  rw [Nat.ModEq] at more
  exact ⟨by rw [more];exact eligible Longest.first_block,(hit _ read).2⟩

/-- Even the improved bound leaves space for at least one whole
    progression of false positives. -/
theorem stricter :
    ∃ p : ℕ, 83 ≤ p ∧ ∀ a n : ℕ,
    ((startsIn a n).card:ℝ) ≤ n*((limitCount:ℝ)/2^83-1/(2:ℝ)^p)+77 := by
  obtain ⟨p,r,le,small,_,bad⟩ := hidden 0 1 (by decide)
  refine ⟨p,le,?_⟩
  intro a n
  let falseHits := seen {r} p a n
  have inGrid : falseHits ⊆ seen retained 83 a n := by
    intro i mem
    obtain ⟨low,mark⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨low,(bad _ (mem_singleton.mp mark)).1⟩
  have dis : Disjoint (startsIn a n) falseHits := by
    apply disjoint_left.mpr
    intro i ok mem
    have left := (mem_filter.mp ok).2 0 (by decide)
    have right := (bad _ (mem_singleton.mp (mem_filter.mp mem).2)).2
    rw [left] at right
    omega
  have cap : ((startsIn a n).card:ℝ) + falseHits.card ≤ (seen retained 83 a n).card := by
    have sum := card_le_card (union_subset (subgrid a n) inGrid)
    rw [card_union_of_disjoint dis] at sum
    exact_mod_cast sum
  have bottom := (abs_sub_le_iff.mp
    (basic_drift (e:=p) (S:={r}) (by simpa) a n)).2
  rw [card_singleton,Nat.cast_one] at bottom
  have top := (abs_sub_le_iff.mp (error_bound a n)).1
  rw [precise_counts.2.2] at top
  unfold falseHits at cap
  rw [mul_sub]
  linarith only [top,cap,bottom]

theorem no_fixed_digits (e N : ℕ) :
    ∃ s t : ℕ, N < s ∧ N < t ∧ s%2^e=t%2^e ∧ fullBlock s ∧ ¬fullBlock t := by
  obtain ⟨x,big,pay,ok⟩ := arithmetic (Ico 6063 6107) (2^e) (Nat.two_pow_pos _) N
  have full : fullBlock (6063+x) := by
    intro j less
    rw [add_right_comm]
    exact keeps_full ok (mem_Ico.mpr (by omega)) (Longest.first_block j less)
  obtain ⟨t,large,rem,lost⟩ := arbitrarily_late 1 e (6063%2^e) N (Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨6063+x,t,by omega,large,?_,full,?_⟩
  · rw [rem,Nat.add_mod,Nat.mod_eq_zero_of_dvd pay,add_zero,Nat.mod_mod]
  intro bad
  have eq : (places t).card=t := by simpa using bad 0 (by decide)
  rw [eq] at lost
  omega

end Stripes.Duo

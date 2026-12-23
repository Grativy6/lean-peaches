import Through53
import Through61
import Through63

/- Fresh evaluations of the two-sample search. No previously checked
   list is substituted. The run count stays unbounded. -/
namespace Window.Samples
open Window.Warning Window.K
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem exception : later 1 = [23] := by decide +kernel

private theorem empty5 : later 2 = [] := by decide +kernel
private theorem empty7 : later 3 = [] := by decide +kernel
private theorem empty9 : later 4 = [] := by decide +kernel
private theorem empty11 : later 5 = [] := by decide +kernel
private theorem empty13 : later 6 = [] := by decide +kernel
private theorem empty15 : later 7 = [] := by decide +kernel
private theorem empty17 : later 8 = [] := by decide +kernel
private theorem empty19 : later 9 = [] := by decide +kernel
private theorem empty21 : later 10 = [] := by decide +kernel
private theorem empty23 : later 11 = [] := by decide +kernel
private theorem empty25 : later 12 = [] := by decide +kernel
private theorem empty27 : later 13 = [] := by decide +kernel
private theorem empty29 : later 14 = [] := by decide +kernel
private theorem empty31 : later 15 = [] := by decide +kernel
private theorem empty33 : later 16 = [] := by decide +kernel
private theorem empty35 : later 17 = [] := by decide +kernel
private theorem empty37 : later 18 = [] := by decide +kernel
private theorem empty39 : later 19 = [] := by decide +kernel
private theorem empty41 : later 20 = [] := by decide +kernel

theorem through_sixty_three (m n : ℕ) (lo : 2 ≤ m) (hi : m ≤ 31) :
    Extra n (2*m+1) ↔ n=2*(2*m+1)+1 := by
  have nil : later m = [] := by
    have e : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 ∨ m=31 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact empty5
    · exact empty7
    · exact empty9
    · exact empty11
    · exact empty13
    · exact empty15
    · exact empty17
    · exact empty19
    · exact empty21
    · exact empty23
    · exact empty25
    · exact empty27
    · exact empty29
    · exact empty31
    · exact empty33
    · exact empty35
    · exact empty37
    · exact empty39
    · exact empty41
    · exact empty43
    · exact empty45
    · exact empty47
    · exact empty49
    · exact empty51
    · exact empty53
    · exact empty55
    · exact empty57
    · exact empty59
    · exact empty61
    · exact empty63
  rw [odd_iff _ _ (by omega),nil]
  simp

theorem odd_sixty_three (n k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 63) (odd : Odd k) :
    Extra n k ↔ n=2*k+1 ∨ (k=3 ∧ n=23) := by
  obtain ⟨m,rfl⟩ := odd
  by_cases small : m=1
  · subst m
    rw [odd_iff 1 n (by decide),exception,List.mem_singleton,and_iff_right (show 2*1+1=3 by decide)]
  · rw [through_sixty_three _ _ (by omega) (by omega)]
    omega

theorem blind_zero :
    above 2 91 = [90] ∧ above 2 90 = [] ∧ above 3 24 = [23] ∧
    above 3 23 = [] ∧ above 16 (2^64) = [] := by decide +kernel

end Window.Samples

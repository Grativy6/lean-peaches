import ExactSieve
namespace Window.Missing
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000

theorem point14_4_2 (N : ℕ) : (support 14 4 2 N).card=13 := by
  rw [evaluate (p:=3) (s:=1) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point14_4_3 (N : ℕ) : (support 14 4 3 N).card=12 := by
  rw [evaluate (p:=3) (s:=1) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point14_4_11 (N : ℕ) : (support 14 4 11 N).card=12 := by
  rw [evaluate (p:=3) (s:=5) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point14_4_12 (N : ℕ) : (support 14 4 12 N).card=11 := by
  rw [evaluate (p:=3) (s:=5) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_6_4 (N : ℕ) : (support 46 6 4 N).card=46 := by
  rw [evaluate (p:=5) (s:=1) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_6_5 (N : ℕ) : (support 46 6 5 N).card=44 := by
  rw [evaluate (p:=5) (s:=2) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_6_6 (N : ℕ) : (support 46 6 6 N).card=43 := by
  rw [evaluate (p:=5) (s:=2) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_7_8 (N : ℕ) : (support 46 7 8 N).card=45 := by
  rw [evaluate (p:=5) (s:=3) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_7_9 (N : ℕ) : (support 46 7 9 N).card=44 := by
  rw [evaluate (p:=5) (s:=4) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_7_10 (N : ℕ) : (support 46 7 10 N).card=44 := by
  rw [evaluate (p:=5) (s:=4) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_7_11 (N : ℕ) : (support 46 7 11 N).card=43 := by
  rw [evaluate (p:=5) (s:=5) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_8_10 (N : ℕ) : (support 46 8 10 N).card=45 := by
  rw [evaluate (p:=5) (s:=4) (by decide) (by decide) (by decide)]
  decide +kernel

theorem point46_8_11 (N : ℕ) : (support 46 8 11 N).card=43 := by
  rw [evaluate (p:=5) (s:=5) (by decide) (by decide) (by decide)]
  decide +kernel

theorem at_four (d N : ℕ) :
    (support 14 4 d N).card=12 ↔ 3≤d ∧ d≤11 := by
  have a := point14_4_2 N
  have b := point14_4_3 N
  have c := point14_4_11 N
  have e := point14_4_12 N
  by_cases h : 3≤d
  · by_cases g : d≤11
    · have := thresholds 14 4 3 d N h
      have := thresholds 14 4 d 11 N g
      omega
    have := thresholds 14 4 12 d N (by omega)
    omega
  have := thresholds 14 4 d 2 N (by omega)
  omega

theorem at_six (d N : ℕ) : (support 46 6 d N).card=44 ↔ d=5 := by
  by_cases low : d<5
  · have := point46_6_4 N
    have := thresholds 46 6 d 4 N (by omega)
    omega
  by_cases high : 5<d
  · have := point46_6_6 N
    have := thresholds 46 6 6 d N (by omega)
    omega
  have := point46_6_5 N
  rw [show d=5 by omega]
  omega

theorem at_seven (d N : ℕ) :
    (support 46 7 d N).card=44 ↔ d=9 ∨ d=10 := by
  by_cases low : d<9
  · have := point46_7_8 N
    have := thresholds 46 7 d 8 N (by omega)
    omega
  by_cases high : 10<d
  · have := point46_7_11 N
    have := thresholds 46 7 11 d N (by omega)
    omega
  interval_cases d
  · exact iff_of_true (point46_7_9 N) (.inl rfl)
  · exact iff_of_true (point46_7_10 N) (.inr rfl)

theorem at_eight (d N : ℕ) : (support 46 8 d N).card≠44 := by
  by_cases low : d≤10
  · have := point46_8_10 N
    have := thresholds 46 8 d 10 N low
    omega
  have := point46_8_11 N
  have := thresholds 46 8 11 d N (by omega)
  omega

end Window.Missing

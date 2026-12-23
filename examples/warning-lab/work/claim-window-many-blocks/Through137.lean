import Batch13
import Batch31
import Batch65
import Batch83
import Batch101
import Batch119
import TwoPairs
import All137
import SharpCut
import FindAll

namespace Window.OddSurvey
open Window.Warning Window.K Window.Samples

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
set_option Elab.async false

-- The earlier row scan covers short lists without an interpolation assumption.
theorem only_11 (n : ℕ) : Extra n 11 ↔ n=23 := by
  have none : later 5 = [] := by decide +kernel
  have test := Window.Samples.odd_iff 5 n (by decide)
  rw [none] at test
  simpa using test

theorem only_27 (n : ℕ) : Extra n 27 ↔ n=55 := by
  have none : later 13 = [] := by decide +kernel
  have test := Window.Samples.odd_iff 13 n (by decide)
  rw [none] at test
  simpa using test

theorem only_29 (n : ℕ) : Extra n 29 ↔ n=59 := by
  have none : later 14 = [] := by decide +kernel
  have test := Window.Samples.odd_iff 14 n (by decide)
  rw [none] at test
  simpa using test

theorem odd_high (k n : ℕ) (lo : 5≤k) (hi : k≤137) (odd : Odd k) :
    Extra n k ↔ n=2*k+1 := by
  obtain ⟨m,rfl⟩ := odd
  have bot : 2≤m := by omega
  have top : m≤68 := by omega
  clear lo hi
  interval_cases m
  · exact five_iff n
  · exact seven_iff n
  · exact nine_iff n
  · exact only_11 n
  · exact only_13 n
  · exact only_15 n
  · exact only_17 n
  · exact only_19 n
  · exact only_21 n
  · exact only_23 n
  · exact only_25 n
  · exact only_27 n
  · exact only_29 n
  · exact only_31 n
  · exact only_33 n
  · exact only_35 n
  · exact only_37 n
  · exact only_39 n
  · exact only_41 n
  · exact only_43 n
  · exact only_45 n
  · exact only_47 n
  · exact only_49 n
  · exact only_51 n
  · exact only_53 n
  · exact only_55 n
  · exact only_57 n
  · exact only_59 n
  · exact only_61 n
  · exact only_63 n
  · exact only_65 n
  · exact only_67 n
  · exact only_69 n
  · exact only_71 n
  · exact only_73 n
  · exact only_75 n
  · exact only_77 n
  · exact only_79 n
  · exact only_81 n
  · exact only_83 n
  · exact only_85 n
  · exact only_87 n
  · exact only_89 n
  · exact only_91 n
  · exact only_93 n
  · exact only_95 n
  · exact only_97 n
  · exact only_99 n
  · exact only_101 n
  · exact only_103 n
  · exact only_105 n
  · exact only_107 n
  · exact only_109 n
  · exact only_111 n
  · exact only_113 n
  · exact only_115 n
  · exact only_117 n
  · exact only_119 n
  · exact only_121 n
  · exact only_123 n
  · exact only_125 n
  · exact only_127 n
  · exact only_129 n
  · exact only_131 n
  · exact only_133 n
  · exact only_135 n
  · exact one_hundred_thirty_seven n

theorem odd_through_137 (k n : ℕ) (hi : k≤137) (odd : Odd k) :
    Extra n k ↔ (k=1 ∧ ∃ b : ℕ, 2≤b ∧ n+1=2^b) ∨
      (3≤k ∧ n=2*k+1) ∨ (k=3 ∧ n=23) := by
  by_cases low : 5≤k
  · rw [odd_high k n low hi odd]
    omega
  have := Nat.odd_iff.mp odd
  rcases (by omega : k=1 ∨ k=3) with rfl|rfl
  · simp [one_iff]
  · norm_num [three_iff]
end Window.OddSurvey

import Eighteen
namespace Window.Settling
open Window.K Window.Cover Window.Census

theorem ten_digit_split :
    signal 10 = 378 ∧ now 3 10 378 = 33 ∧ forest 3 10 378 = none ∧
      mirror 10 = 648 ∧ now 3 10 648 = 33 := by decide +kernel

-- The fixed number 378 starts on the special path, then leaves it.
theorem fork_at_sixteen :
    signal 15 = 378 ∧ signal 16 = 33146 ∧
    now 3 16 378 = 257 ∧ now 3 16 33146 = 257 ∧
    now 3 17 378 = 513 ∧ now 3 17 (signal 17) = 513 ∧
    now 3 18 378 = 1025 ∧ now 3 18 (signal 18) = 513 := by decide +kernel

theorem same_until (b : ℕ) (hb : b ≤ 15) : signal b ≡ 378 [MOD 2^b] := by
  have h := coherent b 15 hb
  rwa [fork_at_sixteen.1] at h

theorem changed : ¬signal 16 ≡ 378 [MOD 2^16] := by decide +kernel

theorem fixed378 :
    ∀ b ≥ 18, ∀ y, 378 ≡ y [MOD 2^18] → (rows 3 b y).card = 1025 :=
  fun b h y e => whole (k:=3) (B:=18) (y:=378) (c:=1025) (by decide +kernel) b y h e

theorem needle : (rows 3 7 (signal 7)).card = 17 :=
  (reaches_line 7 (by decide)).trans (by decide)

theorem sharp_meter : forest 3 2 0 = none ∧ now 3 2 0 = line 3 2 ∧
    now 3 3 0 = 5 ∧ now 3 3 4 = 1 := by decide +kernel

theorem regular17 (y : ℕ) : Fixed 17 (fun _ => y) :=
  prime_constant 17 y (by decide)

theorem even16 : testNumber 16 0 ≠ 0 :=
  near_prime (p:=13) (h:=3) (by decide) (by decide) (by decide) (by decide)

theorem even18 : testNumber 18 0 ≠ 0 :=
  near_prime (p:=17) (h:=1) (by decide) (by decide) (by decide) (by decide)

-- A control on the negative witness test only. At X=1, X²-17
-- is -16 and the derivative is 2, so the finite condition is met.
theorem check17 :
    pairAt 1 [-17,0,1] = (-16,2) ∧ Liftable (-16) 2 1 ∧ ¬ Liftable (-4) 2 1 :=
  by decide +kernel

end Window.Settling

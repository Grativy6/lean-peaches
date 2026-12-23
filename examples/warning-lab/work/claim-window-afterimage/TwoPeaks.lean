import SixTurns
import AddressList
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k a d b : ℕ}

theorem away (k b a d : ℕ) :
    ((states k b 0) \ (slice k b 0 a d)).card =
    (states k b 0).card-(slice k b 0 a d).card :=
  card_sdiff_of_subset (Finset.filter_subset _ _)

theorem bump14 (b : ℕ) (lo : 6≤b) :
    (slice 14 b 0 138 3).card=(if b<12 then 2^(1+b/2) else 0) := by
  have rule (x b : ℕ) (xok : x≡138 [MOD 2^3]) :
      2^b∣ways x 14 ↔ b≤11 ∧ x≡138 [MOD 2^half (b+4)] :=
    roof14 x b (xok.trans (by decide))
  rw [slice_roof rule]
  by_cases sm : b<12
  · have lg : Nat.log2 14=3 := by decide
    rw [ite_eq_left (show b≤11 by omega),ite_eq_left sm,lg,space,half,
        ite_eq_left (by omega : max 3 ((b+4+1)/2)≤3+b)]
    congr 1;omega
  rw [ite_eq_right (show ¬b≤11 by omega),ite_eq_right sm]

theorem count14 (b : ℕ) (lo : 6≤b) :
    (states 14 b 0).card=60+(if b<12 then 2^(1+b/2) else 0) := by
  by_cases hi : 12≤b
  · rw [ite_eq_right (Nat.not_lt.mpr hi),Nat.add_zero]
    exact (first14 12).mpr le_rfl b hi 0 (dvd_zero _)
  rw [table verified14 (dvd_zero _)]
  interval_cases b <;> decide +kernel

theorem outside14 (b : ℕ) (lo : 6≤b) :
    ((states 14 b 0) \ (slice 14 b 0 138 3)).card=60 := by
  rw [away,count14 b lo,bump14 b lo,Nat.add_sub_cancel]

theorem bump29 (b : ℕ) (lo : 8≤b) :
    (slice 29 b 0 4114 4).card=(if b<20 then 2^(1+b/2) else 0) := by
  have rule (x b : ℕ) (xok : x≡4114 [MOD 2^4]) :
      2^b∣ways x 29 ↔ b≤19 ∧ x≡4114 [MOD 2^half (b+6)] :=
    roof29 x b (xok.trans (by decide))
  rw [slice_roof rule]
  by_cases sm : b<20
  · have lg : Nat.log2 29=4 := by decide
    rw [ite_eq_left (show b≤19 by omega),ite_eq_left sm,lg,space,half,
        ite_eq_left (by omega : max 4 ((b+6+1)/2)≤4+b)]
    congr 1;omega
  rw [ite_eq_right (show ¬b≤19 by omega),ite_eq_right sm]

theorem count29 (b : ℕ) (lo : 8≤b) :
    (states 29 b 0).card=308+(if b<20 then 2^(1+b/2) else 0) := by
  by_cases hi : 20≤b
  · rw [ite_eq_right (Nat.not_lt.mpr hi),Nat.add_zero]
    exact (first29 20).mpr le_rfl b hi 0 (dvd_zero _)
  rw [table verified29 (dvd_zero _)]
  interval_cases b <;> decide +kernel

theorem outside29 (b : ℕ) (lo : 8≤b) :
    ((states 29 b 0) \ (slice 29 b 0 4114 4)).card=308 := by
  rw [away,count29 b lo,bump29 b lo,Nat.add_sub_cancel]

theorem gate14 :
    addresses tree14=12 ∧
    ∀ n, Extra n 14 → matchesAt 14 28 0 n tree14 0=1 :=
  ⟨by decide +kernel,required verified14 (by rw [chart14.threshold];decide)⟩

theorem gate29 :
    addresses tree29=27 ∧
    ∀ n, Extra n 29 → matchesAt 29 58 0 n tree29 0=1 :=
  ⟨by decide +kernel,required verified29 (by rw [chart29.threshold];decide)⟩

theorem gate46 :
    addresses tree46=44 ∧
    ∀ n, Extra n 46 → matchesAt 46 92 0 n tree46 0=1 :=
  ⟨by decide +kernel,required verified46 (by rw [chart46.threshold];decide)⟩

theorem gate27 :
    addresses tree27=25 ∧
    ∀ n, Extra n 27 → matchesAt 27 54 0 n tree27 0=1 :=
  ⟨by decide +kernel,required verified27 (by rw [chart27.threshold];decide)⟩

theorem gate91 :
    addresses tree91=89 ∧
    ∀ n, Extra n 91 → matchesAt 91 182 0 n tree91 0=1 :=
  ⟨by decide +kernel,required verified91 (by rw [chart91.threshold];decide)⟩

theorem gate123 :
    addresses tree123=121 ∧
    ∀ n, Extra n 123 → matchesAt 123 246 0 n tree123 0=1 :=
  ⟨by decide +kernel,required verified123 (by rw [chart123.threshold];decide)⟩

end Window.Spill

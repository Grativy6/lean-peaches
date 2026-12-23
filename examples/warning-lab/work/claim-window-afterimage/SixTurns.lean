import SixCeilings
import LastFork
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option Elab.async false

theorem chart14 : Chart 14 tree14 6 12 60 124 := by decide +kernel

theorem first14 (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states 14 u z).card=60) ↔ 12≤b :=
  chart14.first verified14 b

theorem fork14 :
    (states 14 11 0).card=124 ∧ (states 14 12 0).card=60 ∧
    (states 14 12 2048).card=188 :=
  chart14.turn verified14 (t:=11) (by decide)

theorem price14 (b z : ℕ) (le : 12≤b) (low : 2^12∣z) :
    Cover.Given 14 b z 6 ∧ ¬Cover.Given 14 b z 5 :=
  ⟨(chart14.price verified14 (by decide) le low _).mpr (by decide),
    fun bad => (by decide : ¬60≤2^5)
      ((chart14.price verified14 (by decide) le low _).mp bad)⟩

theorem chart29 : Chart 29 tree29 8 20 308 1332 := by decide +kernel

theorem first29 (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states 29 u z).card=308) ↔ 20≤b :=
  chart29.first verified29 b

theorem fork29 :
    (states 29 19 0).card=1332 ∧ (states 29 20 0).card=308 ∧
    (states 29 20 524288).card=2356 :=
  chart29.turn verified29 (t:=19) (by decide)

theorem price29 (b z : ℕ) (le : 20≤b) (low : 2^20∣z) :
    Cover.Given 29 b z 9 ∧ ¬Cover.Given 29 b z 8 :=
  ⟨(chart29.price verified29 (by decide) le low _).mpr (by decide),
    fun bad => (by decide : ¬308≤2^8)
      ((chart29.price verified29 (by decide) le low _).mp bad)⟩

theorem chart46 : Chart 46 tree46 12 11 1224 968 := by decide +kernel

theorem first46 (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states 46 u z).card=1224) ↔ 12≤b :=
  chart46.first verified46 b

theorem fork46 :
    (states 46 11 0).card=968 ∧ (states 46 12 0).card=1224 ∧
    (states 46 12 2048).card=712 :=
  chart46.turn verified46 (t:=11) (by decide)

theorem price46 (b z : ℕ) (le : 12≤b) (low : 2^12∣z) :
    Cover.Given 46 b z 11 ∧ ¬Cover.Given 46 b z 10 :=
  ⟨(chart46.price verified46 (by decide) le low _).mpr (by decide),
    fun bad => (by decide : ¬1224≤2^10)
      ((chart46.price verified46 (by decide) le low _).mp bad)⟩

theorem chart27 : Chart 27 tree27 17 15 8932 4836 := by decide +kernel

theorem first27 (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states 27 u z).card=8932) ↔ 17≤b :=
  chart27.first verified27 b

theorem fork27 :
    (states 27 16 0).card=4836 ∧ (states 27 17 0).card=8932 ∧
    (states 27 17 65536).card=740 :=
  chart27.turn verified27 (t:=16) (by decide)

theorem price27 (b z : ℕ) (le : 17≤b) (low : 2^17∣z) :
    Cover.Given 27 b z 14 ∧ ¬Cover.Given 27 b z 13 :=
  ⟨(chart27.price verified27 (by decide) le low _).mpr (by decide),
    fun bad => (by decide : ¬8932≤2^13)
      ((chart27.price verified27 (by decide) le low _).mp bad)⟩

theorem chart91 : Chart 91 tree91 17 15 47952 31568 := by decide +kernel

theorem first91 (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states 91 u z).card=47952) ↔ 17≤b :=
  chart91.first verified91 b

theorem fork91 :
    (states 91 16 0).card=31568 ∧ (states 91 17 0).card=47952 ∧
    (states 91 17 65536).card=15184 :=
  chart91.turn verified91 (t:=16) (by decide)

theorem price91 (b z : ℕ) (le : 17≤b) (low : 2^17∣z) :
    Cover.Given 91 b z 16 ∧ ¬Cover.Given 91 b z 15 :=
  ⟨(chart91.price verified91 (by decide) le low _).mpr (by decide),
    fun bad => (by decide : ¬47952≤2^15)
      ((chart91.price verified91 (by decide) le low _).mp bad)⟩

theorem chart123 : Chart 123 tree123 17 15 62244 45860 := by decide +kernel

theorem first123 (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states 123 u z).card=62244) ↔ 17≤b :=
  chart123.first verified123 b

theorem fork123 :
    (states 123 16 0).card=45860 ∧ (states 123 17 0).card=62244 ∧
    (states 123 17 65536).card=29476 :=
  chart123.turn verified123 (t:=16) (by decide)

theorem price123 (b z : ℕ) (le : 17≤b) (low : 2^17∣z) :
    Cover.Given 123 b z 16 ∧ ¬Cover.Given 123 b z 15 :=
  ⟨(chart123.price verified123 (by decide) le low _).mpr (by decide),
    fun bad => (by decide : ¬62244≤2^15)
      ((chart123.price verified123 (by decide) le low _).mp bad)⟩

end Window.Spill

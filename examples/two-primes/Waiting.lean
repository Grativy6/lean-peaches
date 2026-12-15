import ThirdCall

/-! A variable spacing version of Room B's seven-stop example. A request
is Green (true) or Quiet (false). Price the same visit-two answer even
after more requests. The first visit is free. -/
namespace PrimeWorkshop.Waiting
open CleanPeaches.FirstDifferent

def locations (m : ℕ) (g : Bool) : List ℕ :=
  if g then [10,3*m+4] else [13,m+10,m+11,m+22,3*m]

def swaps (start : Bool) : List Bool → ℕ
  | [] => 0
  | g :: w => (if start = g then 0 else 1) + swaps g w

def gap (i j : ℕ) := i-j + (j-i)
def leg (f : ℕ → ℕ) (x y : ℕ) := gap x y + f y

def price (m : ℕ) : List Bool → ℕ → ℕ
  | [], _ => 0
  | true :: w, x => min (leg (price m w) x 10) (leg (price m w) x (3*m+4))
  | false :: w, x =>
    min (leg (price m w) x 13) (min (leg (price m w) x (m+10))
      (min (leg (price m w) x (m+11)) (min (leg (price m w) x (m+22))
        (leg (price m w) x (3*m)))))

theorem recurrence (m : ℕ) (word : List Bool) (x budget : ℕ) (g : Bool) :
    price m (g::word) x ≤ budget ↔
      ∃ y ∈ locations m g, gap x y + price m word y ≤ budget := by
  cases g <;> simp [locations,price,leg,min_le_iff]

theorem table (m : ℕ) (base : 30 ≤ m) (w : List Bool) :
    price m w 10 = 3 * swaps true w ∧
    price m w (3*m+4) = min (4*swaps true w) (3*swaps true w + (3*m-12)) ∧
    price m w 13 = 3 * swaps false w ∧
    price m w (m+10) = (if swaps false w = 0 then 0 else 3*swaps false w + (m-3)) ∧
    price m w (m+11) = (if swaps false w = 0 then 0 else 3*swaps false w + (m-2)) ∧
    price m w (m+22) = (if swaps false w = 0 then 0 else 3*swaps false w + (m+9)) ∧
    price m w (3*m) = min (4*swaps false w) (3*swaps false w + (3*m-13)) := by
  induction w with
  | nil => simp [price,swaps]
  | cons g w ih =>
    obtain ⟨a,b,c,d,e,f,h⟩ := ih
    cases g
    · by_cases zero : swaps false w = 0
      · simp [price,swaps,leg,gap,c,d,e,f,h,zero]
        repeat' apply And.intro
        all_goals omega
      · simp [price,swaps,leg,gap,c,d,e,f,h,zero]
        repeat' apply And.intro
        all_goals omega
    · simp [price,swaps,leg,gap,a,b]
      repeat' apply And.intro
      all_goals omega

end PrimeWorkshop.Waiting
